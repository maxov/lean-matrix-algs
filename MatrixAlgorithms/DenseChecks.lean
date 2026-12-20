import MatrixAlgorithms.DenseWork

namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

def noRows : Input := ⟨0, 3, 0, 0⟩
def noCols : Input := ⟨2, 0, 0, 0⟩

example : ∃ n, ExecutesSlice (M := real) 8 (program.program 14)
    (.initList (.inl 0) (enc.encode noRows)) [.inl 0] n ∧ n ≤ 16 := by
  apply mv_run noRows (by decide) _ (by decide)
  change InputFits 8 ([.inl 3, .inr 0, .inr 0, .inr 0, .inl 0] : Cells)
  simp [InputFits, admissible]

example : ∃ n, ExecutesSlice (M := real) 8 (program.program 14)
    (.initList (.inl 0) (enc.encode noCols)) [.inl 2, .inr 0, .inr 0] n ∧ n ≤ 38 := by
  have e : result noCols = [0, 0] := by simp [result, noCols, List.ofFn_succ]
  have fit : InputFits 8 (enc.encode noCols) := by
    change InputFits 8 ([.inl 0, .inl 2, .inl 0, .inl 0] : Cells)
    simp [InputFits, admissible]
  have h := mv_run noCols (by decide) fit (by decide)
  rw [e] at h
  exact h

end
end MatrixAlgorithms.Dense
