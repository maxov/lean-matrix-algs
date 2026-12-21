import AlgorithmTests.Matrix.Tutorial

/-! The same result through halt for three implementations. -/
namespace MatrixAlgorithms.Tutorial
open MatrixAlgorithms.Vector Pipeline Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

private def sample : PairInput := ⟨2,![3,4],![2,1]⟩
private theorem value : error sample = 13 := by
  change (∑ i : Fin 2, ((![3,4] i : ℝ) - ![2,1] i)^2 * ![2,1] i ^ 2) = _
  norm_num [Fin.sum_univ_two]

private theorem fits : InputFits 8 (pairEnc.encode sample) := by
  refine ⟨by decide,?_⟩
  change ∀ v ∈ ([.inl 2,.inr 3,.inr 4,.inl 2,.inr 2,.inr 1] : Cells), admissible 8 v = true
  simp [admissible]

private def returns (p : Block) (budget : ℕ) :=
  ∃ t, ExecutesSlice (M := real) 8 (p.program 0)
    (.initList (.inl 0) (pairEnc.encode sample)) [.inr (error sample)] t ∧ t ≤ budget

example : returns term.program 35 := term.sum_run sample le_rfl (by decide) fits
example : returns separate.code 56 :=
  separate.run source target (a := sample) (by decide) fits
example : returns (reloadSum differenceSquared weightedSquare).code 61 :=
  (reloadSum differenceSquared weightedSquare).run source target (a := sample) (by decide) fits
example : ∃ t, ExecutesSlice (M := real) 8 (term.program.program 0)
    (.initList (.inl 0) (pairEnc.encode sample)) [.inr 13] t ∧ t ≤ 35 := by
  rw [← value]
  exact term.sum_run sample le_rfl (by decide) fits

end
end MatrixAlgorithms.Tutorial
