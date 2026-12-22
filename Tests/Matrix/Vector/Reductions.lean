import Algorithms.Matrix.Vector.Reduction

/-! Standalone executions, including degeneracies and nested scalar expressions. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

private def input : PairInput := ⟨2,![3,-1],![1,0]⟩
private def empty : PairInput := ⟨0,![],![]⟩

private theorem fits : InputFits 8 (pairEnc.encode input) := by
  refine ⟨by decide,?_⟩
  change ∀ v ∈ ([.inl 2,.inr 3,.inr (-1),.inl 2,.inr 1,.inr 0] : Cells), admissible 8 v = true
  simp [admissible]

example : ∃ t, ExecutesSlice (M := real) 8 (differenceSquared.program.program 0)
    (.initList (.inl 0) (pairEnc.encode input)) [.inr 5] t ∧ t ≤ 31 := by
  have h := differenceSquared.sum_run input le_rfl (by decide) fits
  have eq : sumPairs (fun x y => (x-y)^2) input = 5 := by
    change (∑ i : Fin 2, ((![3,-1] i : ℝ) - ![1,0] i)^2) = _
    norm_num [Fin.sum_univ_two]
  rw [eq] at h
  exact h

example : ∃ t, ExecutesSlice (M := real) 8 (product.program.program 0)
    (.initList (.inl 0) (pairEnc.encode empty)) [.inr 0] t ∧ t ≤ 11 := by
  have h := product.sum_run empty le_rfl (by decide) (by
    refine ⟨by decide,?_⟩
    change ∀ v ∈ ([.inl 0,.inl 0] : Cells), admissible 8 v = true
    simp [admissible])
  have eq : sumPairs (· * ·) empty = 0 := by simp [sumPairs,empty]
  rw [eq] at h
  exact h

private def clipped : Scalar (fun x y => min ((x-y)^2/y) y) := by compile_scalar

example : clipped.cost = 8 := rfl
example : ∃ t, ExecutesSlice (M := real) 8 (clipped.program.program 0)
    (.initList (.inl 0) (pairEnc.encode input)) [.inr 1] t ∧ t ≤ 43 := by
  have h := clipped.sum_run input le_rfl (by decide) fits
  have eq : sumPairs (fun x y => min ((x-y)^2/y) y) input = 1 := by
    change (∑ i : Fin 2, min (((![3,-1] i : ℝ) - ![1,0] i)^2 / ![1,0] i) (![1,0] i)) = _
    norm_num [Fin.sum_univ_two]
  rw [eq] at h
  exact h

end
end MatrixAlgorithms.Vector
