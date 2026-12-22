import Algorithms.Graph.Energy.Work

open GraphAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO (fun a : EnergyInput => a.graph.energy a.x)
    (· + 1) EnergyInput.m := energy_work

example : RealComputableInO (fun a : Cut.Instance => a.graph.energy (Cut.indicator a.side))
    (· + 1) Cut.Instance.m := by
  simp_rw [Cut.energy_eq_capacity]
  exact Cut.capacity_work
