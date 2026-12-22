import Algorithms.Matrix.Order.Theory.Tournament
import Algorithms.Matrix.Vector.Update

/-! The tree contains indices. A sentinel n loses without any key read.
The output layout reserves the cell between the two permutations for
the second length header. Scratch starts immediately after the ranks. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n w q p i j k : ℕ} {x : Keys} {s d e : D} {t a r : Table}

abbrev rankBase (p n : ℕ) := p+n+1
abbrev treeBase (p n : ℕ) := rankBase p n+n

structure Header (w n q p : ℕ) (s : D) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  order : s.regs 4 = .inl p
  rank : s.regs 5 = .inl (rankBase p n)
  tree : s.regs 6 = .inl (treeBase p n)
  keys : s.regs 7 = .inl q
  two : s.regs 9 = .inl 2
  safe : q+n ≤ p
  room : p+4*n+1 < 2^w
  wide : 2 < 2^w

def Stored (x : Keys) (n q : ℕ) (s : D) :=
  ∀ i, i < n → s.mem (q+i) = .inr (x i)

/-- Only initialized nodes may be read. Node zero is unused. -/
def Nodes (n p lo : ℕ) (t : Table) (s : D) :=
  ∀ j, lo ≤ j → 0 < j → j < 2*n → t j ≤ n ∧ s.mem (treeBase p n+j) = .inl (t j)

def compareKeys : Block := .seq (loadAt 13 10 7 11) <| .seq (loadAt 14 10 7 12) <|
  .branch (.test .lt ![14,13]) (.op (.copy 11 12)) .skip

def choose : Block :=
  .branch (belowLength 11 2) (.branch (belowLength 12 2) compareKeys .skip) (.op (.copy 11 12))

private theorem low_ne {j k : Reg} (hj : j.val < 10) (hk : 10 ≤ k.val) : j ≠ k :=
  fun eq => (Nat.not_le_of_lt hj) (eq.symm ▸ hk)

theorem choose_spec {l r : ℕ} (h : Header w n q p s) (data : Stored x n q s)
    (left : s.regs 11 = .inl l) (right : s.regs 12 = .inl r) (hl : l ≤ n) (hr : r ≤ n) :
    ∃ d, ExecWithin w choose s d 8 ∧ d.regs 11 = .inl (pick n x l r) ∧
      (∀ j : Reg, j.val < 10 → d.regs j = s.regs j) ∧ d.mem = s.mem := by
  have safe := h.safe
  have room := h.room
  have fit : n < 2^w := by omega
  have test := belowLength_eval fit hl left h.len
  have snd := belowLength_eval fit hr right h.len
  have cp := exec_copy (dst := 11) right (hr.trans_lt fit)
  by_cases a : l < n
  · have yes := test.trans (show some (decide (l < n)) = some true by simp [a])
    by_cases b : r < n
    · have both := snd.trans (show some (decide (r < n)) = some true by simp [b])
      let u := (s.set 10 (.inl (q+l))).set 13 (.inr (x l))
      have fst := exec_loadFieldAt (dst := 13) (tmp := 10) h.keys left
        (by omega : q+l < 2^w) (data _ a)
      have last := exec_loadFieldAt (s := u) (base := 7) (index := 12) (dst := 14) (tmp := 10)
        (a := q) (i := r) h.keys right (by omega : q+r < 2^w) (data _ b)
      let v := (u.set 10 (.inl (q+r))).set 14 (.inr (x r))
      have lt := lt_eval (K := ℝ) (s := v) (a := 14) (b := 13) (x := x r) (y := x l) w rfl rfl
      have keep (j : Reg) (hj : j.val < 10) :
          v.regs j = s.regs j :=
        by simp [v,u,Data.set,low_ne (k := 10) hj (by decide),low_ne (k := 13) hj (by decide),low_ne (k := 14) hj (by decide)]
      by_cases smaller : x r < x l
      · have move := exec_copy (s := v) (dst := 11) (a := 12) (n := r) right (hr.trans_lt fit)
        exact ⟨_,⟨8,le_rfl,.branch_pos yes (.branch_pos both (fst.seq (last.seq
          (.branch_pos (lt.trans (by simp [smaller])) move))))⟩,
          by simp [Data.set,pick,a,b,smaller],
          fun j hj => (Function.update_of_ne (low_ne (k := 11) hj (by decide)) _ _).trans (keep j hj),rfl⟩
      exact ⟨v,⟨8,le_rfl,.branch_pos yes (.branch_pos both (fst.seq (last.seq
        (.branch_neg (lt.trans (by simp [smaller])) .skip))))⟩,
        by rw [show v.regs 11 = .inl l from left]; simp [pick,a,b,smaller],keep,rfl⟩
    exact ⟨s,⟨3,by decide,.branch_pos yes (.branch_neg (snd.trans (by simp [b])) .skip)⟩,
      by simp [pick,a,b,left],fun _ _ => rfl,rfl⟩
  exact ⟨_,⟨3,by decide,.branch_neg (test.trans (by simp [a])) cp⟩,
    by simp [Data.set,pick,a],fun j hj => Function.update_of_ne (low_ne (k := 11) hj (by decide)) _ _,rfl⟩

def matchAt : Block :=
  .seq (.op (.alu .wordMul 10 ![9,8])) <| .seq (loadAt 11 11 6 10) <|
  .seq (.op (.alu .wordAdd 10 ![10,1])) <| .seq (loadAt 12 12 6 10) <|
  .seq choose (storeAt 11 10 6 8)

theorem match_spec {lo : ℕ} (h : Header w n q p s) (data : Stored x n q s)
    (nodes : Nodes n p lo t s) (pos : 0 < i) (lt : i < n) (ready : lo ≤ i+1)
    (cur : s.regs 8 = .inl i) :
    ∃ d, ExecWithin w matchAt s d 16 ∧ Header w n q p d ∧
      d.regs 8 = .inl i ∧ d.regs 3 = s.regs 3 ∧
      Nodes n p (min lo i) (play n x t i) d ∧ Outside s d (treeBase p n) (2*n) := by
  have room := h.room
  have eq : treeBase p n = p+n+1+n := rfl
  obtain ⟨hl,l⟩ := nodes (2*i) (by omega) (by omega) (by omega)
  obtain ⟨hr,r⟩ := nodes (2*i+1) (by omega) (by omega) (by omega)
  have mul := exec_wordMul (dst := 10) h.two cur h.wide (by omega) (by omega)
  let u := s.set 10 (.inl (2*i))
  have left := exec_loadWordAt (s := u) (dst := 11) (tmp := 11) (base := 6) (index := 10)
    h.tree rfl (by omega : treeBase p n+2*i < 2^w) (by omega : t (2*i) < 2^w) l
  let v := (u.set 11 (.inl (treeBase p n+2*i))).set 11 (.inl (t (2*i)))
  have inc := exec_wordAdd (x := v) (dst := 10) (a := 10) (b := 1)
    rfl h.one (by omega : 2*i+1 < 2^w)
  let y := v.set 10 (.inl (2*i+1))
  have right := exec_loadWordAt (s := y) (dst := 12) (tmp := 12) (base := 6) (index := 10)
    h.tree rfl (by omega : treeBase p n+(2*i+1) < 2^w) (by omega : t (2*i+1) < 2^w) r
  let z := (y.set 12 (.inl (treeBase p n+(2*i+1)))).set 12 (.inl (t (2*i+1)))
  have hz : Header w n q p z :=
    ⟨⟨h.one,h.len⟩,h.zero,h.order,h.rank,h.tree,h.keys,h.two,h.safe,room,h.wide⟩
  obtain ⟨d,run,win,keep,mem⟩ := choose_spec hz (x := x) (fun j hj => data j hj) rfl rfl hl hr
  have b : best n x t i ≤ n := by
    rcases (pick_ok n x (t (2*i)) (t (2*i+1))).1 with a|a <;> rw [best,a] <;> assumption
  have cursor := (keep 8 (by decide)).trans cur
  have base := (keep 6 (by decide)).trans h.tree
  have put := exec_storeWordAt (tmp := 10) base cursor (by omega : treeBase p n+i < 2^w)
    (by decide) win (by exact b.trans_lt (by omega))
  refine ⟨_,mul.within.seq (left.within.seq (inc.within.seq (right.within.seq (run.seq put.within)))),
    ⟨⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩,
     (keep 0 (by decide)).trans h.zero,(keep 4 (by decide)).trans h.order,
     (keep 5 (by decide)).trans h.rank,base,(keep 7 (by decide)).trans h.keys,
     (keep 9 (by decide)).trans h.two,h.safe,room,h.wide⟩,
    cursor,keep 3 (by decide),?_,?_⟩
  · intro j hj hp hn
    by_cases same : j = i
    · subst j
      simp only [play,Function.update_self,Data.write]
      exact ⟨b,rfl⟩
    rw [play,Function.update_of_ne same]
    obtain ⟨bound,cell⟩ := nodes j (by omega) hp hn
    exact ⟨bound,(Function.update_of_ne (show treeBase p n+j ≠ treeBase p n+i by omega)
      _ _).trans ((congrFun mem _).trans cell)⟩
  · intro j hj
    exact (Function.update_of_ne (show j ≠ treeBase p n+i by omega) _ _).trans (congrFun mem _)

end
end MatrixAlgorithms.Tournament
