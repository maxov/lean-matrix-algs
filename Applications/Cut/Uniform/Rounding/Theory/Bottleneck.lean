import Algorithms.Graph.Connectivity.Theory.Bottleneck
import Algorithms.Graph.Congestion.Theory.Graph
import Applications.Cut.Uniform.Score.Theory.Basic
import Applications.Cut.Uniform.Analysis.Theory.Final

/-! Compute the clipping certificate without enumerating cuts. The
fallback is the component of vertex zero just before connectivity. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms Sides Finset
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)

def thresholdCut (hn : 2 ≤ n) :=
  G.network.bottleneck (List.finRange m) ⟨0,by omega⟩

theorem threshold_certificate_at (r : Fin n) (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected (List.finRange m) G.src G.dst)
    (density : m ≤ n^2) :
    let a := G.network.bottleneck (List.finRange m) r
    ∃ valid : Cut.Valid a.2, Clipping.Certificate (List.finRange n) (List.finRange m)
      G.src G.dst G.weight a.1 (side a.2 valid) := by
  have h := G.network.bottleneck_spec (List.finRange m) r List.mem_finRange
    (by simpa using hn) pos (fun p same => conn p (fun e _ => same e))
  let a := G.network.bottleneck (List.finRange m) r
  have valid : Cut.Valid a.2 := by
    refine ⟨card_pos.mpr h.nonempty,?_⟩
    simpa only [card_univ,Fintype.card_fin] using
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ a.2,h.proper⟩)
  refine ⟨valid,Clipping.from_edges (graph G loopfree) pos h.positive ?_ ?_ ?_⟩
  · unfold count
    rw [RealCut.count_list,RealCut.count_list,List.length_finRange,List.length_finRange]
    exact_mod_cast density
  · intro S
    by_contra no
    have same := h.connected (· ∈ S.val) (fun e le => by
      by_contra cross
      exact no ⟨e,cross,le⟩)
    obtain ⟨e,_,cross⟩ := crossing (graph G loopfree) conn S
    exact cross (same _ _)
  intro e cross
  apply h.upper
  simp only [side,mem_toList] at cross
  exact cross

theorem threshold_certificate (hn : 2 ≤ n) (loopfree : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected (List.finRange m) G.src G.dst)
    (density : m ≤ n^2) :
    let a := thresholdCut G hn
    ∃ valid : Cut.Valid a.2, Clipping.Certificate (List.finRange n) (List.finRange m)
      G.src G.dst G.weight a.1 (side a.2 valid) :=
  threshold_certificate_at G ⟨0,by omega⟩ hn loopfree pos conn density

end UniformCut.RAM
