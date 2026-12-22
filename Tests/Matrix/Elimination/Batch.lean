import Algorithms.Matrix.Elimination.BatchSolve

/-! Returned tables, including zero columns, with no initialized scratch. -/
namespace MatrixAlgorithms.Elimination.Batch
open MatrixAlgorithms.Dense Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open scoped Matrix
noncomputable section

private def three : Systems := ⟨⟨1,1⟩,3,!![3,-1,4]⟩
private def empty : Systems := ⟨⟨0,0⟩,0,0⟩

example : ∃ t, ExecutesSlice (M := real) 64 (solve.code.program 16)
    (.initList (.inl 0) (encoding.encode three))
    [.inl 1,.inl 3,.inl 3,.inr 3,.inr (-1),.inr 4] t ∧ t ≤ 247 := by
  have h := run (w := 64) (a := three) (by decide) (by
    refine ⟨by decide,?_⟩
    change ∀ v ∈ ([.inl 1,.inl 1,.inl 1,.inr 1,.inl 1,.inl 3,.inl 3,
      .inr 3,.inr (-1),.inr 4] : Cells), admissible 64 v = true
    simp [admissible])
  have eq : solutions three = ⟨1,3,!![3,-1,4]⟩ := by
    change Table.mk 1 3 ((1 : Mat 1 1)⁻¹ * !![3,-1,4]) = _
    simp
  rw [eq] at h
  exact h

example : ∃ t, ExecutesSlice (M := real) 32 (solve.code.program 16)
    (.initList (.inl 0) (encoding.encode empty)) [.inl 0,.inl 0,.inl 0] t ∧ t ≤ 74 := by
  apply run (a := empty) (by decide)
  refine ⟨by decide,?_⟩
  change ∀ v ∈ ([.inl 0,.inl 0,.inl 0,.inl 0,.inl 0,.inl 0] : Cells), admissible 32 v = true
  simp [admissible]

end
end MatrixAlgorithms.Elimination.Batch
