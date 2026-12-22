module
public import Algorithms.Machine.Algebraic.Winner

/-! Fixed-time selection between field registers. Source registers may
alias the destination. A false branch incurs an extra jump, balanced by
an identity move on the true branch. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {r w : ℕ} {s : Data real r} {i j k : Fin r} {x y : ℝ}
    {p : Prop} [Decidable p] {test : Cond real r}

def selectField (test : Cond real r) (i j k : Fin r) : Code real r :=
  .branch test (.seq (.op (.copy i j)) (.op (.copy i i))) (.op (.copy i k))

theorem selectField_spec (i : Fin r) (h : test.eval w s = some (decide p))
    (left : s.regs j = .inr x) (right : s.regs k = .inr y) :
    ∃ t, Exec w (selectField test i j k) s t 3 ∧
      t.regs i = .inr (if p then x else y) ∧ Frame {i} ∅ s t := by
  split
  next yes =>
    let u := s.set i (.inr x)
    have atI : u.regs i = .inr x := by simp [u,Data.set]
    exact ⟨_,.branch_pos (n := 2) (h.trans (by simp [yes]))
      ((exec_realCopy left).seq (exec_realCopy (b := i) atI)),by simp [Data.set],
      (Frame.set ..).trans (Frame.set ..)⟩
  next no =>
    exact ⟨_,.branch_neg (n := 1) (h.trans (by simp [no])) (exec_realCopy (b := i) right),
      by simp [Data.set],Frame.set ..⟩

def setBitIf (test : Cond real r) (i : Fin r) (bit : Bool) : Code real r :=
  .branch test (.op (.const i (.rational (if bit then 1 else 0)))) .skip

theorem setBitIf_spec (bit : Bool) (h : test.eval w s = some (decide p))
    (old : s.regs i = .inr x) :
    ∃ t, Exec w (setBitIf test i bit) s t 2 ∧
      t.regs i = .inr (if p then (if bit then 1 else 0) else x) ∧ Frame {i} ∅ s t := by
  by_cases yes : p
  · rw [ite_eq_left yes]
    cases bit
    · exact ⟨_,.branch_pos (n := 1) (h.trans (by simp [yes])) exec_zero,
        by simp [Data.set],Frame.set ..⟩
    exact ⟨_,.branch_pos (n := 1) (h.trans (by simp [yes])) exec_one,
      by simp [Data.set],Frame.set ..⟩
  rw [ite_eq_right yes]
  exact ⟨_,.branch_neg (n := 0) (h.trans (by simp [yes])) .skip,old,.refl _⟩

end RAMLib.Algebraic
