import Algorithms.Matrix.Order.TournamentMatch

namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n w q p i j k : ℕ} {x : Keys} {s d e : D} {t a r : Table}

structure Input (w n q p : ℕ) (s : D) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  order : s.regs 4 = .inl p
  keys : s.regs 7 = .inl q
  safe : q+n ≤ p
  room : p+4*n+1 < 2^w
  wide : 2 < 2^w

structure Env (w n q p : ℕ) (s d : D) : Prop extends Header w n q p d where
  frame : Outside s d p (4*n+1)

theorem Env.stored (h : Env w n q p s d) (data : Stored x n q s) : Stored x n q d :=
  fun j hj => (h.frame _ (.inl ((Nat.add_lt_add_left hj q).trans_le h.safe))).trans (data j hj)

theorem Env.keep (h : Env w n q p s d) (head : Header w n q p e)
    (rest : Outside d e (treeBase p n) (2*n)) : Env w n q p s e := by
  have eq : treeBase p n = p+n+1+n := rfl
  exact ⟨head,fun j hj => (rest _ (by omega)).trans (h.frame j hj)⟩

theorem Env.cursor (h : Env w n q p s d) (i : ℕ) : Env w n q p s (d.set 8 (.inl i)) :=
  ⟨⟨⟨h.one,h.len⟩,h.zero,h.order,h.rank,h.tree,h.keys,h.two,h.safe,h.room,h.wide⟩,h.frame⟩

theorem Env.index (h : Env w n q p s d) (i : ℕ) : Env w n q p s (d.set 3 (.inl i)) :=
  ⟨⟨⟨h.one,h.len⟩,h.zero,h.order,h.rank,h.tree,h.keys,h.two,h.safe,h.room,h.wide⟩,h.frame⟩

def setup : Block :=
  .seq (.op (.alu .wordAdd 5 ![4,2])) <| .seq (.op (.alu .wordAdd 5 ![5,1])) <|
  .seq (.op (.alu .wordAdd 6 ![5,2])) <| .seq (.op (.const 9 (.word 2))) (.op (.copy 3 0))

theorem setup_spec (h : Input w n q p s) :
    ∃ d, Exec w setup s d 5 ∧ Env w n q p s d ∧ d.regs 3 = .inl 0 := by
  have room := h.room
  have a := exec_wordAdd (dst := 5) h.order h.len (by omega : p+n < 2^w)
  let u := s.set 5 (.inl (p+n))
  have b := exec_wordAdd (x := u) (dst := 5) (a := 5) (b := 1) rfl h.one
    (by omega : p+n+1 < 2^w)
  let v := u.set 5 (.inl (p+n+1))
  have c := exec_wordAdd (x := v) (dst := 6) (a := 5) (b := 2) rfl h.len
    (by omega : p+n+1+n < 2^w)
  let y := v.set 6 (.inl (p+n+1+n))
  have two := exec_word (s := y) (dst := 9) h.wide
  have zero := exec_copy (s := y.set 9 (.inl 2)) (dst := 3) (a := 0) (n := 0)
    h.zero (Nat.two_pow_pos w)
  exact ⟨_,a.seq (b.seq (c.seq (two.seq zero))),
    ⟨⟨⟨h.one,h.len⟩,h.zero,h.order,rfl,rfl,h.keys,rfl,h.safe,h.room,h.wide⟩,fun _ _ => rfl⟩,rfl⟩

def leaf : Block := .seq (.op (.alu .wordAdd 10 ![2,3])) <|
  .seq (storeAt 3 11 6 10) (.op (.alu .wordAdd 3 ![3,1]))

def init : Block := .seq setup <| .seq (.loop (belowLength 3 2) leaf) (.op (.copy 8 3))

structure Building (x : Keys) (w n q p : ℕ) (s : D) (i : ℕ) (d : D) : Prop
    extends Env w n q p s d where
  pos : d.regs 8 = .inl i
  bound : i ≤ n
  partialTree : ∃ t, Built n x t i ∧ Nodes n p i t d

theorem init_spec (x : Keys) (h : Input w n q p s) :
    ∃ d, ExecWithin w init s d (6*n+8) ∧ Building x w n q p s n d := by
  obtain ⟨u,start,env,idx⟩ := setup_spec h
  have room := h.room
  have eq : treeBase p n = p+n+1+n := rfl
  let I (k : ℕ) (d : D) := Env w n q p s d ∧ d.regs 3 = .inl k ∧
    ∀ i, i < k → d.mem (treeBase p n+(n+i)) = .inl i
  have step (k d) (hd : I k d) (lt : k < n) :
      ∃ e, ExecWithin w leaf d e 4 ∧ I (k+1) e := by
    obtain ⟨g,cur,old⟩ := hd
    have sum := exec_wordAdd (dst := 10) g.len cur (by omega : n+k < 2^w)
    let v := d.set 10 (.inl (n+k))
    have put := exec_storeWordAt (s := v) (base := 6) (index := 10) (tmp := 11) (src := 3)
      g.tree rfl (by omega : treeBase p n+(n+k) < 2^w) (by decide) cur (by omega : k < 2^w)
    let y := (v.set 11 (.inl (treeBase p n+(n+k)))).write (treeBase p n+(n+k)) (.inl k)
    have inc := exec_wordAdd (x := y) (dst := 3) (a := 3) (b := 1) cur g.one (by omega : k+1 < 2^w)
    refine ⟨_,(sum.seq (put.seq inc)).within,
      ⟨⟨⟨g.one,g.len⟩,g.zero,g.order,g.rank,g.tree,g.keys,g.two,g.safe,room,g.wide⟩,?_⟩,rfl,?_⟩
    · intro j hj
      exact (Function.update_of_ne (show j ≠ treeBase p n+(n+k) by omega) _ _).trans (g.frame j hj)
    · intro i hi
      by_cases same : i = k
      · subst i; simp [y,Data.write,Data.set]
      exact (Function.update_of_ne (show treeBase p n+(n+i) ≠ treeBase p n+(n+k) by omega) _ _).trans
        (old i (by omega))
  obtain ⟨d,run,g,fin,cells⟩ := scan (body := leaf) (b := 4) 3 2 (by omega : n < 2^w)
    I (fun _ _ h => ⟨h.2.1,h.1.len⟩) ⟨env,idx,by simp⟩ step
  have copy := exec_copy (dst := 8) fin (by omega : n < 2^w)
  refine ⟨_,(start.within.seq (run.seq copy.within)).mono (by omega),g.cursor n,rfl,le_rfl,
    fun i => i-n,⟨fun j hj => by omega,fun j hj _ lt => by omega⟩,?_⟩
  intro j hj _ lt
  refine ⟨by dsimp; omega,?_⟩
  exact (show d.mem (treeBase p n+j) = .inl (j-n) by
    simpa only [Nat.add_sub_of_le hj] using cells (j-n) (by omega))



def down : Block := .seq (.op (.alu .wordSub 8 ![8,1])) matchAt

def build : Block := .seq init <| .seq (.loop (belowLength 1 8) down) (.op (.copy 3 0))

/-- The rank of a vertex needs to be initialized only after the vertex
has been emitted. All other cells in the two arrays may still be dirty. -/
structure Emitted (n p k : ℕ) (x : Keys) (s : D) (t : Table) : Prop where
  tree : Nodes n p 1 t s
  output : ∃ a r, Prefix n x a r t k ∧
    (∀ j, j < k → s.mem (p+j) = .inl (a j)) ∧
    (∀ j, j < k → s.mem (rankBase p n+a j) = .inl (r (a j)))

structure Sorted (x : Keys) (w n q p : ℕ) (s : D) (k : ℕ) (d : D) : Prop
    extends Env w n q p s d where
  idx : d.regs 3 = .inl k
  done : ∃ t, Emitted n p k x d t ∧ Ready n x t 0

theorem build_spec (h : Input w n q p s) (data : Stored x n q s) :
    ∃ d, ExecWithin w build s d (25*n+11) ∧ Sorted x w n q p s 0 d := by
  obtain ⟨u,start,state⟩ := init_spec x h
  have room := h.room
  have step (i d) (hd : Building x w n q p s i d) (hi : 1 < i) :
      ∃ j e, ExecWithin w down d e 17 ∧ Building x w n q p s j e ∧ j < i := by
    have hn := hd.bound
    obtain ⟨t,done,nodes⟩ := hd.partialTree
    have sub := exec_wordSub (dst := 8) hd.pos hd.one (by omega : i < 2^w) hi.le
    have next := hd.toEnv.cursor (i-1)
    obtain ⟨e,run,head,cur,_,tree,rest⟩ := match_spec next.toHeader (next.stored data)
      (t := t) (lo := i) (fun j hj hp hn => nodes j hj hp hn)
      (by omega : 0 < i-1) (by omega) (by omega) rfl
    rw [min_eq_right (by omega : i-1 ≤ i)] at tree
    exact ⟨i-1,e,sub.within.seq run,⟨next.keep head rest,cur,by omega,_,done.step hi hn,tree⟩,
      by omega⟩
  obtain ⟨i,d,run,g,stop⟩ := descend (body := down) (b := 17) 1 8 (by omega : 1 < 2^w)
    id (Building x w n q p s)
    (fun _ _ a => ⟨a.one,a.pos,a.bound.trans_lt (by omega)⟩) state step
  obtain ⟨t,done,nodes⟩ := g.partialTree
  have zero := exec_copy (dst := 3) g.zero (Nat.two_pow_pos w)
  refine ⟨_,(start.seq (run.seq zero.within)).mono (by simp only [id]; omega),
    g.toEnv.index 0,rfl,t,⟨fun j hj hp hn => nodes j (stop.trans hj) hp hn,
      fun _ => 0,fun _ => 0,?_,by simp,by simp⟩,
      fun j pos lt _ => done.played j (by omega) pos lt⟩
  exact ⟨by simp,by simp,by simp,by simp,fun j hj => Or.inl ⟨done.leaves j hj,by simp⟩⟩

end
end MatrixAlgorithms.Tournament
