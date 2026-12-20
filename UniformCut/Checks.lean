import GraphAlgorithms.Banked.PhaseOneChecks
import UniformCut.ListScore

/-! Regression checks for the list and finite-set representations of a cut. -/
namespace UniformCut.Checks
open RealRAM GraphAlgorithms.Electrical RealRAM.PhaseOneChecks RAM

private def reversedLeft : Sides.Side ℝ (List.finRange 4) :=
  ⟨[1, 0], by decide, (bal_pos_iff _ (by decide)).mpr (by unfold Cut.Valid; decide)⟩

/-- Store vertices 1 then 0 in bank 3. The budget includes constructing the
membership vector and evaluating the cut, for arbitrary initial scratch cells. -/
theorem path_list :
    Hoare scoreList (fun s => path.Stored s ∧ s.nat 0 2 = 2 ∧ s.nat 3 0 = 1 ∧ s.nat 3 1 = 0)
      (Cut.output ⟨1, 2, 1/2⟩) 208 := by
  have spec := scoreList_spec path reversedLeft
  rw [show reversedLeft.val.toFinset = left by decide, path_score] at spec
  apply spec.weaken _ (fun _ => id) le_rfl
  rintro s ⟨g, len, a, b⟩
  refine ⟨g, len, ?_⟩
  intro i
  change Fin 2 at i
  fin_cases i
  · exact a
  · exact b

/-- Both orientations of the parallel edges count, while the loop contributes zero. -/
theorem parallel_value :
    Sides.value (List.finRange 3) (List.finRange 4) parallel.weight parallel.src parallel.dst
      (side {0} (by unfold Cut.Valid; decide)) = 5 := by
  rw [value_eq, side_toFinset, parallel_score]

end UniformCut.Checks
