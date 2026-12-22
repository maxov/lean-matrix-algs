import Algorithms.Matrix.DotProduct.Size

/-! Time from the two raw encoded vectors through halt, including
all address calculations and the output lookup. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w b : ℕ}

variable {x y : Fin n → ℤ}

def dotBudget (n b : ℕ) :=
  budget source initCode retrieveCode (9*n+11) (inputSize n b)

def dotTime (n b : ℕ) := 2*dotBudget n b + 4*inputSize n b + 4

theorem compiledDot (hx : IntegerDot.Small x b) (hy : IntegerDot.Small y b) :
    ∃ v, Q.val v = (IntegerDot.dot x y : ℚ) ∧
      Priced genericDot (encode (dotInput x y)) (encode v) (dotBudget n b) := by
  obtain ⟨i,run,time⟩ := Bit.rational_dot x y le_rfl
  rw [← layout] at run
  exact single run (dot_size hx hy) time

theorem twoMachines (hx : IntegerDot.Small x b) (hy : IntegerDot.Small y b) :
    ∃ v p q j, (compile genericDot).ComputesInTimeAndSpace
        (encode (dotInput x y)) (encode v) (dotTime n b) (3*(dotTime n b+1)) ∧
      Bit.Computes (Bit.stream (Bit.pairs x y)) p q j ∧ j ≤ 146 * Bit.scale n b ∧
      Q.val v = (Bit.answer p q : ℚ) ∧ Bit.answer p q = IntegerDot.dot x y := by
  obtain ⟨v,h,c⟩ := compiledDot hx hy
  obtain ⟨p,q,j,g,t,u⟩ := Bit.tapeDot hx hy
  exact ⟨v,p,q,j,c.computes (dot_size hx hy),t,g,by rw [u,h],u⟩

end
end BitComplexity.Wire.RAM
