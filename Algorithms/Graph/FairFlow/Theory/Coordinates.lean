import Algorithms.Graph.Congestion.Theory.MapVertices
import Algorithms.Graph.Congestion.Theory.Reindex
import Algorithms.Graph.FairFlow.Theory.Dimensions

/-! Transport a fair-flow instance to the supplied vertex and edge
numberings. A computed answer can be decoded without requiring any
particular choice among equal-cost cuts or flows. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V W E D I : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [Fintype E] [Fintype D]
    {G : Network V E} {C : I → Finset V} {K : ℝ} {L N : ℕ}
    (e : V ≃ W) (f : D ≃ E)

theorem Controls.coordinates (h : G.Controls C K) :
    ((G.mapVertices e).reindex f).Controls (fun i => (C i).map e.toEmbedding) K := by
  intro d bal tests
  rw [reindex_routes,map_routes]
  apply h (d ∘ e) ((e.sum_comp d).trans bal)
  intro i
  have test := tests i
  rw [sum_map,reindex_cut,map_cut] at test
  exact test

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] in
theorem Ratio.coordinates (h : G.Ratio L) : ((G.mapVertices e).reindex f).Ratio L := by
  intro i
  rw [reindex_sum]
  exact h (f i)

omit [DecidableEq V] [DecidableEq W] in
theorem Dimensions.coordinates [Fintype I] (h : G.Dimensions C N) :
    ((G.mapVertices e).reindex f).Dimensions (fun i => (C i).map e.toEmbedding) N := by
  exact ⟨(Fintype.card_congr e.symm).trans_le h.vertices,(Fintype.card_congr f).trans_le h.edges,
    h.rows,by simpa only [testEntries,card_map] using h.entries,h.pos⟩

omit [Fintype V] [Fintype W] in
theorem Fair.decode {s t : V} {S : Finset W} {x : D → ℝ}
    (h : ((G.mapVertices e).reindex f).Fair (e s) (e t) K S x) :
    G.Fair s t K (S.map e.symm.toEmbedding) (x ∘ f.symm) := by
  apply (map_fair e).mp
  have eq : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by ext; simp
  rw [eq]
  exact (reindex_fair f).mp h

end GraphAlgorithms.Congestion.Network
