import Algorithms.Matrix.Core.Memory
import Mathlib.Analysis.Real.Sqrt

/-!
# Turning a real iteration bound into a word

There is no unit-cost field-to-word cast on Frontier. A field counter used for
the stopping test and a word counter used by the caller advance together.
The linear conversion cost is absorbed by the ensuing iterations.
-/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

def advanceCount : Block :=
  .seq (.op (.alu .add 6 ![6,7])) (.op (.alu .wordAdd 16 ![16,1]))

def stepCount : Block :=
  .seq (.loop (.test .lt ![6,11]) advanceCount) (.op (.alu .wordAdd 16 ![16,1]))

variable {w : ℕ} {s : D} {x : ℝ}

private theorem countFrom {i j : ℕ} (eq : i+j = ⌈x⌉₊) (fit : ⌈x⌉₊ + 1 < 2^w)
    (one : s.regs 1 = .inl 1) (unit : s.regs 7 = .inr 1)
    (limit : s.regs 11 = .inr x) (idx : s.regs 16 = .inl i) (val : s.regs 6 = .inr (i : ℝ)) :
    ∃ t, Exec (M := real) w (.loop (.test .lt ![6,11]) advanceCount) s t (4*j+2) ∧
      t.regs 16 = .inl ⌈x⌉₊ ∧ Frame {6,16} ∅ s t := by
  induction j generalizing i s with
  | zero =>
    have no : ¬ (i : ℝ) < x := by rw [← Nat.lt_ceil]; omega
    rw [Nat.add_zero] at eq
    exact ⟨s,.loop_exit ((lt_eval w val limit).trans (by simp [no])),eq ▸ idx,Frame.refl _⟩
  | succ j ih =>
    have yes : (i : ℝ) < x := Nat.lt_ceil.mp (by omega)
    have a := exec_add (dst := 6) (w := w) val unit
    have b := exec_wordAdd (x := s.set 6 (.inr ((i : ℝ)+1))) (dst := 16)
      (a := 16) (b := 1) (u := i) (v := 1) idx one (by omega : i+1 < 2^w)
    let d := (s.set 6 (.inr ((i : ℝ)+1))).set 16 (.inl (i+1))
    have step : Exec w advanceCount s d 2 := a.seq b
    obtain ⟨t,run,out,rest⟩ := ih (s := d) (i := i+1) (by omega) one unit limit rfl
      (by rw [Nat.cast_succ]; rfl)
    rw [show 4*(j+1)+2 = 2+(4*j+2)+2 by omega]
    refine ⟨t,.loop_iter ((lt_eval w val limit).trans (by simp [yes])) step run,out,
      Frame.trans ?_ rest⟩
    exact ((Frame.set s 6 (.inr ((i : ℝ)+1))).mono (by simp) le_rfl).trans ((Frame.set _ 16 _).mono (by simp) le_rfl)

theorem stepCount_spec (fit : ⌈x⌉₊ + 1 < 2^w) (one : s.regs 1 = .inl 1)
    (unit : s.regs 7 = .inr 1) (limit : s.regs 11 = .inr x)
    (idx : s.regs 16 = .inl 0) (val : s.regs 6 = .inr 0) :
    ∃ t, Exec w stepCount s t (4*⌈x⌉₊+3) ∧ t.regs 16 = .inl (⌈x⌉₊ + 1) ∧
      Frame {6,16} ∅ s t := by
  obtain ⟨d,run,count,fr⟩ := countFrom (Nat.zero_add _) fit one unit limit idx
    (by rw [Nat.cast_zero]; exact val)
  have endStep := exec_wordAdd (dst := 16) count ((fr.reg 1 (by decide)).trans one) fit
  exact ⟨_,run.seq endStep,rfl,fr.trans ((Frame.set d 16 _).mono (by simp) le_rfl)⟩

end
end MatrixAlgorithms.Kernel
