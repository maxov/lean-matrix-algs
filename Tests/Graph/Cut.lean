import Algorithms.Graph.Cut.Call
import Algorithms.Graph.Basic.Theory.Parallel
import Algorithms.Graph.Examples.Theory.Path

namespace GraphAlgorithms.Cut.Checks
open Electrical (path left)
open MatrixAlgorithms (Vec D)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Matrix Finset
noncomputable section

theorem path_score : Cut.score path left = ⟨1,2,1/2⟩ := by
  have boundary : Cut.capacity path left = 1 := by
    rw [Cut.capacity, Fin.sum_univ_three, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    norm_num [path]
  rw [Cut.score, Cut.expansion, boundary, show Cut.balance left = 2 by decide]
  norm_num

/-- The caller supplies arbitrary memory beyond the input. -/
theorem path_evaluator (s : D) (stored : OutputsSlice s.mem 0 (membership path left).cells)
    (ptr : s.regs 11 = .inl 15) :
    ∃ t, ExecWithin (M := real) 6 scoreAt s t 105 ∧ OutputsSlice t.mem 0 (membership path left).cells ∧
      slice 11 outputEnc 6 ⟨1,2,1/2⟩ t ∧ MatrixAlgorithms.Kernel.Outside s t 15 3 := by
  rw [← path_score]
  exact evaluate_keep path left le_rfl stored ptr (by decide) (by decide)

theorem empty_score (s : D) (stored : OutputsSlice s.mem 0 (membership path ∅).cells)
    (ptr : s.regs 11 = .inl 15) :
    ∃ t, ExecWithin (M := real) 6 scoreAt s t 105 ∧ slice 11 outputEnc 6 ⟨0,0,0⟩ t := by
  obtain ⟨t,run,_,ans,_⟩ := evaluate_keep path ∅ le_rfl stored ptr (by decide) (by decide : 15+3 ≤ 2^6)
  exact ⟨t,run,by simpa [score,capacity,expansion,balance] using ans⟩

theorem endpoint : Cut.expansion path {0} = 1 := by
  rw [Cut.expansion, show Cut.balance ({0} : Finset (Fin 4)) = 1 by decide,
    Cut.capacity, Fin.sum_univ_three, ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
  norm_num [path]

/-- The loop contributes nothing, reversed parallel edges both contribute,
and a zero-capacity edge to the remaining vertex has no effect. -/
def parallel : Graph 3 4 :=
  ⟨![0,0,1,0], ![0,1,0,2], ![99,2,3,0], by intro i; fin_cases i <;> norm_num⟩

example : ¬parallel.NoParallelEdges := by
  intro h
  apply (by decide : (1 : Fin 4) ≠ 2)
  apply h
  simp [parallel]

theorem parallel_score : Cut.expansion parallel {0} = 5 := by
  rw [Cut.expansion, show Cut.balance ({0} : Finset (Fin 3)) = 1 by decide,
    Cut.capacity, Fin.sum_univ_four, ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  change ((0 + 2 + 3 + 0) / (↑(1 : ℕ) : ℝ)) = 5
  norm_num

theorem invalid_sides : ¬Cut.Valid (∅ : Finset (Fin 4)) ∧ ¬Cut.Valid (univ : Finset (Fin 4)) :=
  by simp [Cut.Valid]

def signal : Vec 4 := ![5,3,-3,-5]

theorem path_energy : path.energy signal = 44 ∧ dotProduct signal signal = 68 := by
  rw [Graph.energy_eq, Fin.sum_univ_three]
  constructor
  · change (1 : ℝ)*(5-3)^2 + 1*(3-(-3))^2 + 1*((-3)-(-5))^2 = 44
    norm_num
  · norm_num [signal, dotProduct, Fin.sum_univ_succ]

end
end GraphAlgorithms.Cut.Checks
