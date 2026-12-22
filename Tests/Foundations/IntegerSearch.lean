module
import Algorithms.Machine.IntegerSearch.Rounded
import Mathlib.Data.Rat.Floor

/-! These numbers do not have to fit into six-bit words. -/
namespace RAMLib.Algebraic.IntegerSearch
open Cslib.GenericRAM

private def reg := Function.Embedding.refl (Fin 7)
private def start (x : ℚ) : Data (ordered ℚ) 7 := ⟨fun _ => .inr x,fun _ => .inl 0⟩

example : ∃ d, Exec (M := ordered ℚ) 6 (ceil reg) (start (-1/2)) d 7 ∧ d.regs 3 = .inr 0 := by
  have h := ceil_spec (u := reg) (s := start (-1/2)) (x := -1/2) 6 rfl
  rw [show ⌈(-1/2 : ℚ)⌉₊ = 0 by decide +kernel,Nat.cast_zero] at h
  exact h

example : ∃ d, Exec (M := ordered ℚ) 6 (ceil reg) (start (257/2)) d 99 ∧ d.regs 3 = .inr 129 := by
  have h := ceil_spec (u := reg) (s := start (257/2)) (x := 257/2) 6 rfl
  rw [show ⌈(257/2 : ℚ)⌉₊ = 129 by decide +kernel,show ceilCost 129 = 99 by decide +kernel] at h
  exact h

example : ∃ d, Exec (M := ordered ℚ) 6 (sqrt reg) (start 1000000) d 120 ∧ d.regs 3 = .inr 1000 := by
  have h := sqrt_spec (u := reg) (s := start 1000000) (n := 1000000) 6 rfl
  rw [show sqrtCost 1000000 = 120 by decide +kernel,show Nat.sqrt 1000000 = 1000 by decide +kernel] at h
  exact h

end RAMLib.Algebraic.IntegerSearch
