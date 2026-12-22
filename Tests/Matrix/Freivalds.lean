import Algorithms.Matrix.Freivalds.Law

namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private def mismatch : Input := ⟨1,2,0,0,1,[true,false],by decide⟩

example : ∃ j, ExecutesSlice (M := real) 24 (program.program 18)
    (.initList (.inl 0) (enc.encode mismatch)) [.inl 0] j ∧ j ≤ 151 := by
  have bad : (test mismatch.A mismatch.B mismatch.C).attempt (mismatch.tape.take (test mismatch.A mismatch.B mismatch.C).width) = some () := by
    have ne : vector 1 [true] ≠ 0 := by
      intro e
      have h := congrFun e 0
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    simp [mismatch,test,ne.symm]
  have r : used mismatch = 1 := by
    change RAMLib.Tape.blocks (test mismatch.A mismatch.B mismatch.C) 2 mismatch.tape = 1
    rw [RAMLib.Tape.blocks,bad]
  have v : verify mismatch = false := by
    unfold verify accepts
    rw [show mismatch.k = 2 by rfl,Cslib.Probability.BlockRejectionSpec.decodeTrials_succ,bad]
    rfl
  obtain ⟨j,run,le⟩ := executes (x := mismatch) (w := 24) (by decide)
  rw [v] at run
  rw [price,r] at le
  exact ⟨j,run,le⟩

example : (BitString.sampleList 2).eval.map (accepts mismatch.A mismatch.B mismatch.C 2) true ≤
    (1/2 : ENNReal)^2 := by
  apply sound _ _ _ _ (BitString.eval_sampleList 2) (by decide)
  simp [mismatch]

example : ∃ j, ExecutesSlice (M := real) 16 (program.program 18)
    (.initList (.inl 0) (enc.encode ⟨0,1,0,0,0,[],by decide⟩)) [.inl 1] j ∧ j ≤ 73 := by
  let x : Input := ⟨0,1,0,0,0,[],by decide⟩
  have eq : verify x = true := complete _ _ _ (by simp [x]) _ _
  obtain ⟨j,run,le⟩ := executes (x := x) (w := 16) (by unfold x; decide)
  rw [eq] at run
  have count : used x ≤ 1 := (cap x).1
  refine ⟨j,run,le.trans ?_⟩
  rw [price,show fee x.n = 53 by rfl]
  omega

end
end MatrixAlgorithms.Freivalds
