import Algorithms.Laplacian.Factor.LowDegree.Ledger

/-! One scan counts rejected loops and increments the stale count of
each endpoint in the projected star. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {N d n w b : ℕ} {s : D}

open Finset

theorem count_step (f : Fin d → Fin N) (i : Fin N) (j : Fin d) :
    Low.count f i (j.val+1) = Low.count f i j.val + if f j = i then 1 else 0 := by
  have eq (k : Fin d) : (if k.val < j.val+1 ∧ f k = i then 1 else 0) =
      (if k.val < j.val ∧ f k = i then 1 else 0) + if k = j then
        (if f k = i then 1 else 0) else 0 := by
    by_cases e : k = j
    · subst k; simp
    rw [ite_eq_right e,add_zero]
    split_ifs <;> first | rfl | omega
  simp only [Low.count,eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem loops_step (f g : Fin d → Fin N) (j : Fin d) :
    Low.loops f g (j.val+1) = Low.loops f g j.val + if f j = g j then 2 else 0 := by
  have eq (k : Fin d) : (if k.val < j.val+1 ∧ f k = g k then 2 else 0) =
      (if k.val < j.val ∧ f k = g k then 2 else 0) + if k = j then
        (if f k = g k then 2 else 0) else 0 := by
    by_cases e : k = j
    · subst k; simp
    rw [ite_eq_right e,add_zero]
    split_ifs <;> first | rfl | omega
  simp only [Low.loops,eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem loops_le (f g : Fin d → Fin N) (a : ℕ) : Low.loops f g a ≤ Low.loops f g d := by
  refine sum_le_sum fun j _ => ?_
  simp only [j.isLt,true_and]
  split_ifs <;> grind

def deduct : Block :=
  .branch (.test .wordEq ![8,9])
    (.seq (.op (.alu .wordSub 12 ![12,1])) (.op (.alu .wordSub 12 ![12,1]))) .skip

theorem deduct_spec {i j : Fin N} (one : s.regs 1 = .inl 1) (acc : s.regs 12 = .inl b)
    (a : s.regs 8 = .inl i.val) (c : s.regs 9 = .inl j.val)
    (fit : N < 2^w) (big : b < 2^w) (le : (if i = j then 2 else 0) ≤ b) :
    ∃ t, ExecWithin w deduct s t 4 ∧ t.regs 12 = .inl (b-(if i = j then 2 else 0)) := by
  have cmp : (Cond.test (M := real) .wordEq ![8,9]).eval w s =
      some (decide (i = j)) := by
    simp [Cond.eval,real,model,evalTest,admissible,Fin.forall_fin_two,a,c,
      i.isLt.trans fit,j.isLt.trans fit,Fin.ext_iff]
  by_cases eq : i = j
  · rw [ite_eq_left eq] at le ⊢
    have sub := exec_wordSub (dst := 12) acc one big (by omega)
    have again := exec_wordSub (s := s.set 12 (.inl (b-1))) (a := 12) (b := 1)
      (dst := 12) (i := b-1) (j := 1) rfl one (by omega : b-1 < 2^w) (by omega)
    exact ⟨_,(.branch_pos (cmp.trans (by simp [eq])) (sub.seq again).within :
      ExecWithin w deduct s _ (2+1)).mono (by decide),rfl⟩
  rw [ite_eq_right eq,Nat.sub_zero]
  exact ⟨s,⟨2,by decide,.branch_neg (cmp.trans (by simp [eq])) .skip⟩,acc⟩

def measure : Block :=
  .seq (loadAt 8 8 6 3) <| .seq (loadAt 9 9 4 3) deduct

def bump : Block :=
  .seq (loadAt 8 8 16 3) <| .seq (loadAt 9 9 14 8) <|
  .seq (.op (.alu .wordAdd 9 ![9,1])) <| .seq (storeAt 9 11 14 8)
    (.op (.alu .wordAdd 3 ![3,1]))

theorem bump_spec {p l i j a : ℕ}
    (one : s.regs 1 = .inl 1) (ptr : s.regs 14 = .inl p) (ends : s.regs 16 = .inl l)
    (index : s.regs 3 = .inl i) (cell : s.mem (l+i) = .inl j)
    (val : s.mem (p+j) = .inl a) (low : p+j < 2^w) (high : l+i < 2^w)
    (next : i+1 < 2^w) (fit : a+1 < 2^w) :
    ∃ t, Exec w bump s t 8 ∧ t.regs 3 = .inl (i+1) ∧
      t.mem = Function.update s.mem (p+j) (.inl (a+1)) := by
  refine ⟨_,thenDo 6 (exec_loadWordAt ends index high (by omega) cell) <|
    thenDo 4 (exec_loadWordAt (a := p) (i := j) (by exact ptr) rfl low (by omega) (by exact val)) <|
    thenDo 3 (exec_wordAdd (u := a) (v := 1) rfl (by exact one) fit) <|
    thenDo 1 (exec_storeWordAt (a := p) (i := j) (j := a+1) (by exact ptr) rfl low
      (by decide) rfl fit) (exec_wordAdd (by exact index) (by exact one) next),rfl,rfl⟩

def adjust := sweep 2 (loadAt 12 12 14 23) (.seq measure bump)

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
