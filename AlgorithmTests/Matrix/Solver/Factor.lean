import LinearSolvers.Factor.Work
import AlgorithmTests.Matrix.Solver.Preconditioned

/-! A dependent pair of edits tests both traversal orders. The second
source is the first destination and gets its new value, 5. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Operator
open SparseFactor (Raw family Edit)
noncomputable section

private def edits : List (Edit 2) := [⟨0,1,2,by decide⟩,⟨1,0,3,by decide⟩]

private def test (d : Vec 2) : Input (fun m n => PLift (m = n)) Raw :=
  ⟨2,⟨rfl⟩,⟨rfl,edits,d⟩,0,![1,2],1,1⟩

private theorem test_run (reuse : Bool) (d : Vec 2) :
    ∃ t, ExecutesSlice (M := real) 8 ((program unit family reuse).program 0)
      (.initList (.inl 0) ((enc unit family).encode (test d)))
      (vectorEnc.encode (List.ofFn (SparseFactor.action edits d ![1,2]))) t ∧ t ≤ 243 := by
  have fit : InputFits 8 ((enc unit family).encode (test d)) := by
    constructor
    · exact (by decide : 22 ≤ 2^8)
    change ∀ v ∈ ([.inl 2,.inr 0,.inr 0,.inl 2,.inr 1,.inr 2,.inl 0,.inr 1,.inl 1,
      .inl 12,.inl 2,.inl 0,.inl 1,.inl 2,.inl 1,.inl 0,.inl 2,.inr 2,.inr 3,
      .inl 2,.inr (d 0),.inr (d 1)] : Cells), admissible 8 v = true
    simp [admissible]
  obtain ⟨t,run,cost⟩ := solve_run unit family reuse (test d) (by cases reuse <;> decide)
    (by cases reuse
        · exact (by decide : 29 < 2^8)
        · exact (by decide : 27 < 2^8)) fit
  have value : step unit family (test d) (test d).x = SparseFactor.action edits d ![1,2] := by
    change (0 : Vec 2) + (1:ℝ) • SparseFactor.action edits d (![1,2] - (0 : Vec 2)) = _
    simp
  rw [one unit family (test d) rfl,value] at run
  exact ⟨_,run,cost.trans le_rfl⟩

private theorem value (d : Vec 2) :
    SparseFactor.action edits d ![1,2] =
      ![5 / d 0 + 3 * (17 / d 1), 17 / d 1 + 2 * (5 / d 0 + 3 * (17 / d 1))] := by
  change SparseFactor.run (SparseFactor.transposed edits)
    (SparseFactor.divide d (SparseFactor.run edits ![1,2])) = _
  funext i
  fin_cases i <;> norm_num [edits, SparseFactor.run, SparseFactor.transposed, SparseFactor.divide,
    Edit.apply, Edit.swap, Pi.single_apply, Matrix.vecHead, Matrix.vecTail]

theorem dependent_run (reuse : Bool) :
    ∃ t, ExecutesSlice (M := real) 8 ((program unit family reuse).program 0)
      (.initList (.inl 0) ((enc unit family).encode (test ![5,17])))
      [.inl 2,.inr 4,.inr 9] t ∧ t ≤ 243 := by
  have h := test_run reuse ![5,17]
  rw [value] at h
  norm_num at h
  exact h

example (reuse : Bool) :
    ∃ t, ExecutesSlice (M := real) 8 ((program unit family reuse).program 0)
      (.initList (.inl 0) ((enc unit family).encode (test 0)))
      [.inl 2,.inr 0,.inr 0] t ∧ t ≤ 243 := by
  have h := test_run reuse 0
  rw [value] at h
  simp at h
  exact h

end
end MatrixAlgorithms.Preconditioned
