import Algorithms.Solvers.Richardson.Dense.Work

namespace MatrixAlgorithms.Richardson
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

/-- Two half steps for the scalar identity system take 0 to 2 to 3. -/
def small : Input := ⟨1, 1, ![0], ![4], 1/2, 2⟩

example : ∃ n, ExecutesSlice (M := real) 8 (program.program 0)
    (.initList (.inl 0) (enc.encode small)) [.inl 1, .inr 3] n ∧ n ≤ 160 := by
  have result : solve small = [3] := by
    change List.ofFn (step small (step small small.x)) = _
    unfold step small
    norm_num [List.ofFn_succ, Matrix.one_mulVec]
  have fit : InputFits 8 (enc.encode small) := by
    change InputFits 8 ([.inl 1, .inr 0, .inl 1, .inl 1, .inr 1,
      .inl 1, .inr 4, .inr (1/2), .inl 2] : Cells)
    simp [InputFits, admissible]
  have h := solve_run small (by decide) fit
  rw [result] at h
  exact h

end
end MatrixAlgorithms.Richardson
