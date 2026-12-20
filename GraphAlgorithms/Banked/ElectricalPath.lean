import GraphAlgorithms.Banked.ElectricalDense
import Mathlib.Tactic.FinCases

/-! Exact regression for the unit path 0—1—2—3, with starts 0 and 1. -/
namespace RealRAM.Electrical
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

theorem path_program (D : ShiftedSolver) :
    Hoare (program D) (fun s => path.Stored s ∧ Holds 5 (Cut.indicator left) s)
      (fun t => Holds 6 pathVoltage t ∧ Holds 7 (![1/7,3/7,1/7] : Vec 3) t ∧ t.scalar 8 0 = 3/7)
      (D.setupCost 4 3 + (D.callCost 4 3 + 111)) := by
  have e : responseCost D 4 3 = D.callCost 4 3 + 111 := by rw [response_cost]
  rw [← e, ← path_voltage, ← path_current, ← path_escape]
  exact (program_spec D path left).post fun _ h => ⟨h.voltage, h.flow, h.mass⟩

/-- No solver parameter or input witness is needed for the dense implementation. -/
theorem path_dense :
    Hoare (program dense) (fun s => path.Stored s ∧ Holds 5 (Cut.indicator left) s)
      (fun t => Holds 6 pathVoltage t ∧ Holds 7 (![1/7,3/7,1/7] : Vec 3) t ∧ t.scalar 8 0 = 3/7)
      6463 := by
  rw [← path_voltage, ← path_current, ← path_escape]
  exact (dense_spec path left).post fun _ h => ⟨h.voltage, h.flow, h.mass⟩

end
end RealRAM.Electrical
