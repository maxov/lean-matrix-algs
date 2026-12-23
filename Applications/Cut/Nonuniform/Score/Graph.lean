import Applications.Cut.Nonuniform.Relaxation.Theory.Graph
import Algorithms.Graph.Energy.Work

namespace SC
open GraphAlgorithms MatrixAlgorithms
variable {n m : ℕ} (G : Graph n m)

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic in
/-- On a supplied membership vector, even for empty or full sides, write the
cost to the caller's output address. Other cells may hold arbitrary live data. -/
theorem graph_cut_spec (S : Finset (Fin n)) {w out : ℕ} {s : D}
    (wide : 6 ≤ w) (fit : InputFits w (EnergyInput.mk n m G (Cut.indicator S)).cells)
    (stored : OutputsSlice s.mem 0 (EnergyInput.mk n m G (Cut.indicator S)).cells)
    (ptr : s.regs 11 = .inl out) (room : out < 2^w) :
    ∃ t, ExecWithin w energyAt s t (17*m + 13) ∧ RAMLib.Frame (M := real) Set.univ {out} s t ∧
      t.mem out = .inr (cost (graphWeights G) (cut S)) ∧ t.regs 11 = .inl out := by
  rw [graph_cut_cost, ← Cut.energy_eq_capacity]
  exact energyAt_spec ⟨n, m, G, Cut.indicator S⟩ wide fit stored ptr room

/-- Uniform exact-real RAM cost for the cut objective, with input given by
the edge list and the membership vector. No dense matrix is allocated. -/
theorem graph_cut_work : Cslib.GenericRAM.Algebraic.RealComputableInO
    (fun a : Cut.Instance => cost (graphWeights a.graph) (cut a.side)) (· + 1) Cut.Instance.m := by
  simp_rw [graph_cut_cost]
  exact GraphAlgorithms.Cut.capacity_work

end SC
