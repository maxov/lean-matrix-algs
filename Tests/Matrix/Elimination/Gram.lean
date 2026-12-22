import Algorithms.Matrix.Elimination.Gram

namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Elimination
noncomputable section

example : ExecutesSlice (M := real) 8 (gramCheck.program 6)
    (.initList (.inl 0) (tableEnc.encode ⟨0,4,0⟩)) [.inr 1] 51 := by
  have run := gramCheck_spec (0 : Mat 0 4) (w := 8) (by decide) (by decide)
  simpa [success,encReal,gramTime,encField_encode] using run

example : ExecutesSlice (M := real) 8 (gramCheck.program 6)
    (.initList (.inl 0) (tableEnc.encode ⟨1,0,0⟩)) [.inr 0] 149 := by
  have run := gramCheck_spec (0 : Mat 1 0) (w := 8) (by decide) (by decide)
  simpa [success,encReal,gramTime,encField_encode] using run

example : ExecutesSlice (M := real) 40 (gramCheck.program 6)
    (.initList (.inl 0) (tableEnc.encode ⟨2,2,1⟩)) [.inr 1] 793 := by
  have run := gramCheck_spec (1 : Mat 2 2) (w := 40) (by decide) (by decide)
  simpa [success,encReal,gramTime,encField_encode] using run

end
end MatrixAlgorithms.Dense
