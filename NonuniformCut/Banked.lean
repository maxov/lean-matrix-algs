import NonuniformCut.Graph
import GraphAlgorithms.Banked.Cut

namespace SC
open RealRAM
variable {n m : ℕ} (G : Graph n m)

/-- A stored membership vector suffices to evaluate one cut weight in one pass. -/
theorem graph_cut_spec {s : Memory} {a out : BankId} {S : Finset (Fin n)}
    (hg : G.Stored s) (hw : 0 ≠ out) (ha : a ≠ out) (hx : Holds a (Cut.indicator S) s) :
    Hoare (Graph.quadratic a out) (· = s)
      (fun t => ScalarFrame out s t ∧ t.scalar out 0 = cost (graphWeights G) (cut S))
      (3 + (3 + m * 25)) := by
  rw [graph_cut_cost, ← Cut.energy_eq_capacity]
  exact Graph.quadratic_spec hg hw ha hx

end SC
