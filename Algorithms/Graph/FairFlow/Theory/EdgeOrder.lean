import Algorithms.Graph.Congestion.Theory.SourceOrder
import Algorithms.Graph.FairFlow.Theory.NodeOrder

/-! Enumerate ordinary edges from the source incidences only, then
the three columns of spokes. Filtering by capacity removes boundary
edges and zero spokes. Parallel edges keep their distinct indices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Finset RAMLib.Sequence
variable {V E : Type} [DecidableEq V] {U : Finset V} {k m : ℕ}
    (G : Network V E) (order : Fin m ≃ E) (o : Fin k ≃ ↥U)

def outgoing := G.sourceScan order (leafList o)

theorem outgoing_unique : (outgoing G order o).Nodup :=
  G.sourceScan_unique order (leafList_spec o).nodup

theorem mem_outgoing (e : E) : e ∈ outgoing G order o ↔ G.src e ∈ U :=
  (G.mem_sourceScan order _ e).trans ((leafList_spec o).mem _)

variable [Fintype E] [Fintype V] (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ U → 0 ≤ c i v)

def edges :=
  ((outgoing G order o).map Sum.inl ++ (hubs ×ˢ leafList o).map Sum.inr).filter
    (fun i => decide ((G.attach U c nn).cap i ≠ 0))

theorem edges_spec : Enumerates (live (G.attach U c nn).cap) (edges G order o c nn) := by
  constructor
  · exact List.Nodup.filter _ (nodup_sum (outgoing_unique G order o)
      ((by decide : hubs.Nodup).product (leafList_spec o).nodup))
  rintro (e|⟨i,v⟩)
  · by_cases h : G.src e ∈ U <;> simp [edges,mem_outgoing,attach,induced,h]
  have hi : i ∈ hubs := by rcases i with _|(_|_) <;> decide
  by_cases h : v ∈ U <;> simp [edges,attach,(leafList_spec o).mem,h,hi]

def edgeOrder [DecidableEq E] := (edges_spec G order o c nn).order

end GraphAlgorithms.Congestion.Network.Regional
