import GraphAlgorithms.ElectricalPath
import GraphAlgorithms.Banked.ElectricalDense

namespace RealRAM.Electrical
open GraphAlgorithms.Electrical
noncomputable section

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
