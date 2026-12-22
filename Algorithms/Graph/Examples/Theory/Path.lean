import Algorithms.Graph.Electrical.Theory.Load
import Mathlib.Tactic.FinCases

/-! Exact regression for the unit path 0—1—2—3, with starts 0 and 1. -/
namespace GraphAlgorithms.Electrical
open MatrixAlgorithms (Vec)
open Matrix
noncomputable section

def path : Graph 4 3 :=
  ⟨![0,1,2], ![1,2,3], fun _ => 1, fun _ => zero_le_one⟩

def left : Finset (Fin 4) := {0,1}

def pathVoltage : Vec 4 := ![6/7,5/7,2/7,1/7]

private theorem values : pathVoltage 0 = 6/7 ∧ pathVoltage 1 = 5/7 ∧
    pathVoltage 2 = 2/7 ∧ pathVoltage 3 = 1/7 := ⟨rfl, rfl, rfl, rfl⟩

theorem path_voltage : P path *ᵥ Cut.indicator left = pathVoltage := by
  symm
  apply unique
  rw [add_mulVec, one_mulVec, path.lap_apply, path.transpose_apply]
  ext i
  fin_cases i <;> simp (config := { decide := true }) [Graph.gather, Graph.flux, path,
    Cut.indicator, Fin.sum_univ_succ, values.1, values.2.1, values.2.2.1,
    values.2.2.2] <;> norm_num [pathVoltage]

theorem path_current : current path left = ![1/7,3/7,1/7] := by
  rw [current, path_voltage]
  ext i
  fin_cases i <;> norm_num [Graph.flux, path, values.1, values.2.1,
    values.2.2.1, values.2.2.2]

theorem path_escape : outflow path left (current path left) = 3/7 := by
  rw [outflow, divergence, path_voltage]
  rw [left, Finset.sum_pair (by decide)]
  norm_num [Cut.indicator, pathVoltage]

end
end GraphAlgorithms.Electrical
