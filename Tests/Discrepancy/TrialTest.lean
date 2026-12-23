import Applications.Discrepancy.Rounding.TrialTest

namespace MatrixDiscrepancy.Algorithm.TrialTest
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

-- Equality takes the successful path. Rejection takes one fewer control step.
example : ∃ n, ExecutesSlice (M := ordered ℚ) 4 (program.program 0)
    (.initList (.inl 0) [.inr 5, .inr 3, .inr 2]) [.inr 1] n ∧ n ≤ 12 := by
  simpa [enc, decision, show (2:ℚ) ≤ 5 - 3 by norm_num] using run ((5:ℚ),3,2) 4 le_rfl

example : ∃ n, ExecutesSlice (M := ordered ℚ) 4 (program.program 0)
    (.initList (.inl 0) [.inr 5, .inr 3, .inr 4]) [.inr 0] n ∧ n ≤ 12 := by
  simpa [enc, decision, show ¬(4:ℚ) ≤ 5 - 3 by norm_num] using run ((5:ℚ),3,4) 4 le_rfl

end
end MatrixDiscrepancy.Algorithm.TrialTest
