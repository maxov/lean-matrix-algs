import GraphAlgorithms.CutScore

/-! Check the assembled cut program on both sides of the size comparison. -/
namespace GraphAlgorithms.Cut.Checks
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Scan
noncomputable section

-- Two parallel edges cross the cut. The loop contributes nothing.
def edges : Graph 3 3 := ⟨![0,0,2], ![2,2,2], ![2,3,7],
  by intro i; fin_cases i <;> norm_num⟩

def large : Instance := ⟨3,3,edges,{0,1},by unfold Valid; decide⟩

example : ∃ t, ExecutesSlice (M := real) 6 (scoreProgram.program 0)
    (.initList (.inl 0) (input large).cells) [.inr 5,.inr 1,.inr 5] t ∧ t ≤ 94 := by
  have fit : InputFits 6 (input large).cells := by
    refine ⟨by decide, ?_⟩
    change ∀ v ∈ ([.inl 3,.inl 0,.inl 2,.inr 2,.inl 0,.inl 2,.inr 3,
      .inl 2,.inl 2,.inr 7,.inl 3,.inr 1,.inr 1,.inr 0] : Cells), admissible 6 v = true
    simp [admissible]
  have h := score_run large 6 le_rfl fit
  have result : evaluateScore large = ⟨5,1,5⟩ := by
    change score edges {0,1} = _
    norm_num [score, expansion, balance, capacity, edges, Fin.sum_univ_succ, min_def]
  rw [result] at h
  simpa [outputEnc,large] using h

-- The side and its complement tie. The edge loop exits before its first read.
def tie : Instance := ⟨2,0,⟨Fin.elim0, Fin.elim0, 0, fun e => Fin.elim0 e⟩,{0},by unfold Valid; decide⟩

example : ∃ t, ExecutesSlice (M := real) 6 (scoreProgram.program 0)
    (.initList (.inl 0) (input tie).cells) [.inr 0,.inr 1,.inr 0] t ∧ t ≤ 37 := by
  have fit : InputFits 6 (input tie).cells := by
    refine ⟨by decide, ?_⟩
    change ∀ v ∈ ([.inl 0,.inl 2,.inr 1,.inr 0] : Cells), admissible 6 v = true
    simp [admissible]
  have h := score_run tie 6 le_rfl fit
  have result : evaluateScore tie = ⟨0,1,0⟩ := by
    change score (m := 0) (n := 2) tie.graph {0} = _
    norm_num [score, expansion, balance, capacity]
  rw [result] at h
  simpa [outputEnc,tie] using h

example : ¬ Valid (∅ : Finset (Fin 2)) := by unfold Valid; decide
example : ¬ Valid (Finset.univ : Finset (Fin 2)) := by unfold Valid; decide

end
end GraphAlgorithms.Cut.Checks
