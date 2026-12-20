import GraphAlgorithms.Banked.Graph
import GraphAlgorithms.SimpleGraph

namespace GraphAlgorithms.Graph
open Matrix RealRAM
noncomputable section
variable {n m : ℕ} (G : Graph n m)

theorem simple_spec (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (lists : G.adjacency = H.adjMatrix ℝ) (s : Memory) (x : Vec n) (hg : G.Stored s)
    (hx : Holds 1 x s) :
    Hoare (applyLap 1 2) (· = s)
      (fun t => ScalarFrame 2 s t ∧ Holds 2 (H.lapMatrix ℝ *ᵥ x) t) (lapTime n m) := by
  rw [← G.simple_lap H lists]
  exact lap_spec hg (by decide) (by decide) hx

end
end GraphAlgorithms.Graph

namespace RealRAM.Graph
export GraphAlgorithms.Graph (
  adjacency degree_eq adjacency_nonneg degree_nonneg lap_eq simple_lap simple_spec)
end RealRAM.Graph
