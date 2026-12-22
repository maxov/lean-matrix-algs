import Algorithms.Matrix.Order.TournamentBuild

namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n w q p i j k : ℕ} {x : Keys} {s d e : D} {t a r : Table}

/-- Output one vertex, record its inverse rank and invalidate its leaf. -/
def extract : Block :=
  .seq (loadAt 11 10 6 1) <| .seq (storeAt 11 10 4 3) <| .seq (storeAt 3 10 5 11) <|
  .seq (.op (.alu .wordAdd 8 ![2,11])) <| .seq (storeAt 2 10 6 8) <|
  .seq (.op (.alu .wordDiv 8 ![8,9])) (.op (.alu .wordAdd 3 ![3,1]))

structure Repairing (x : Keys) (w n q p : ℕ) (s : D) (k i : ℕ) (d : D) : Prop
    extends Env w n q p s d where
  idx : d.regs 3 = .inl k
  pos : d.regs 8 = .inl i
  bound : i < n
  partialTree : ∃ t, Emitted n p k x d t ∧ Ready n x t i

private def writes (d : D) (n p k v : ℕ) :=
  Function.update (Function.update (Function.update d.mem (p+k) (.inl v))
    (rankBase p n+v) (.inl k)) (treeBase p n+(n+v)) (.inl n)

private theorem Emitted.extend (h : Emitted n p k x d t) (ok : Ready n x t 0) (hk : k < n)
    (mem : e.mem = writes d n p k (t 1)) :
    Emitted n p (k+1) x e (Function.update t (n+t 1) n) := by
  obtain ⟨a,r,b,vertex,rank⟩ := h.output
  obtain ⟨win,_,fresh⟩ := b.winner ok hk
  have er : rankBase p n = p+n+1 := rfl
  have et : treeBase p n = rankBase p n+n := rfl
  have first (j) (hj : j < k+1) :
      e.mem (p+j) = .inl (Function.update a k (t 1) j) := by
    rw [mem,writes,Function.update_of_ne (show p+j ≠ treeBase p n+(n+t 1) by omega),
      Function.update_of_ne (show p+j ≠ rankBase p n+t 1 by omega)]
    by_cases eq : j = k
    · subst j; simp
    rw [Function.update_of_ne (show p+j ≠ p+k by omega),Function.update_of_ne eq,vertex j (by omega)]
  refine ⟨?_,_,_,b.extend ok hk,first,?_⟩
  · intro j lo pos hi
    rw [mem,writes]
    by_cases eq : j = n+t 1
    · subst j; simp
    obtain ⟨bound,cell⟩ := h.tree j lo pos hi
    rw [Function.update_of_ne eq,
      Function.update_of_ne (show treeBase p n+j ≠ treeBase p n+(n+t 1) by omega),
      Function.update_of_ne (show treeBase p n+j ≠ rankBase p n+t 1 by omega),
      Function.update_of_ne (show treeBase p n+j ≠ p+k by omega)]
    exact ⟨bound,cell⟩
  · intro j hj
    rw [mem,writes]
    by_cases eq : j = k
    · subst j
      rw [Function.update_self,Function.update_self,
        Function.update_of_ne (show rankBase p n+t 1 ≠ treeBase p n+(n+t 1) by omega),
        Function.update_self]
    have bound := b.bound j (by omega)
    have ne := fresh j (by omega)
    rw [Function.update_of_ne eq,Function.update_of_ne ne,
      Function.update_of_ne (show rankBase p n+a j ≠ treeBase p n+(n+t 1) by omega),
      Function.update_of_ne (show rankBase p n+a j ≠ rankBase p n+t 1 by omega),
      Function.update_of_ne (show rankBase p n+a j ≠ p+k by omega)]
    exact rank j (by omega)

theorem extract_spec (h : Sorted x w n q p s k d) (hk : k < n) :
    ∃ i e, Exec w extract d e 11 ∧ Repairing x w n q p s (k+1) i e := by
  obtain ⟨t,done,ok⟩ := h.done
  obtain ⟨a,r,b,_⟩ := done.output
  have win := (b.winner ok hk).1
  have room := h.room
  have er : rankBase p n = p+n+1 := rfl
  have et : treeBase p n = rankBase p n+n := rfl
  have read := exec_loadWordAt (dst := 11) (tmp := 10) h.tree h.one
    (by omega : treeBase p n+1 < 2^w) (by omega : t 1 < 2^w)
    (done.tree 1 le_rfl (by decide) (by omega)).2
  let u := (d.set 10 (.inl (treeBase p n+1))).set 11 (.inl (t 1))
  have fst := exec_storeWordAt (s := u) (base := 4) (index := 3) (src := 11) (tmp := 10)
    h.order h.idx (by omega : p+k < 2^w) (by decide) rfl (by omega : t 1 < 2^w)
  let v := (u.set 10 (.inl (p+k))).write (p+k) (.inl (t 1))
  have snd := exec_storeWordAt (s := v) (base := 5) (index := 11) (src := 3) (tmp := 10)
    h.rank rfl (by omega : rankBase p n+t 1 < 2^w) (by decide) h.idx (by omega : k < 2^w)
  let y := (v.set 10 (.inl (rankBase p n+t 1))).write (rankBase p n+t 1) (.inl k)
  have sum := exec_wordAdd (x := y) (a := 2) (b := 11) (dst := 8)
    h.len rfl (by omega : n+t 1 < 2^w)
  let z := y.set 8 (.inl (n+t 1))
  have put := exec_storeWordAt (s := z) (base := 6) (index := 8) (src := 2) (tmp := 10)
    h.tree rfl (by omega : treeBase p n+(n+t 1) < 2^w) (by decide) h.len (by omega : n < 2^w)
  let l := (z.set 10 (.inl (treeBase p n+(n+t 1)))).write (treeBase p n+(n+t 1)) (.inl n)
  have parent := exec_wordDiv (s := l) (a := 8) (b := 9) (dst := 8)
    rfl h.two (by omega : n+t 1 < 2^w) h.wide (by decide)
  let g := l.set 8 (.inl ((n+t 1)/2))
  have inc := exec_wordAdd (x := g) (a := 3) (b := 1) (dst := 3)
    h.idx h.one (by omega : k+1 < 2^w)
  refine ⟨(n+t 1)/2,_,read.seq (fst.seq (snd.seq (sum.seq (put.seq (parent.seq inc))))),
    ⟨⟨⟨h.one,h.len⟩,h.zero,h.order,h.rank,h.tree,h.keys,h.two,h.safe,h.room,h.wide⟩,?_⟩,
    rfl,rfl,by omega,_,done.extend ok hk rfl,replace_leaf ok (by omega)⟩
  intro j hj
  change writes d n p k (t 1) j = _
  rw [writes,Function.update_of_ne (show j ≠ treeBase p n+(n+t 1) by omega),
    Function.update_of_ne (show j ≠ rankBase p n+t 1 by omega),
    Function.update_of_ne (show j ≠ p+k by omega)]
  exact h.frame j hj


end
end MatrixAlgorithms.Tournament
