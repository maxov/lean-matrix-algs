import Algorithms.Graph.Congestion.Theory.Fair

/-! Change vertex coordinates without changing flow coordinates.
Transport divergence, cut capacities, routing and fair answers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V W E : Type} (G : Network V E) (e : V ≃ W)

def mapVertices : Network W E where
  src := e ∘ G.src
  dst := e ∘ G.dst
  cap := G.cap
  nonneg := G.nonneg

variable [DecidableEq V] [DecidableEq W]

theorem map_cross (S : Finset V) (i : E) :
    (G.mapVertices e).cross (S.map e.toEmbedding) i = G.cross S i := by
  simp [cross,mapVertices]

variable [Fintype E]

theorem map_cut (S : Finset V) :
    (G.mapVertices e).cut (S.map e.toEmbedding) = G.cut S := by
  simp only [cut,map_cross]
  rfl

theorem map_net (f : E → ℝ) (v : V) :
    (G.mapVertices e).net f (e v) = G.net f v := by
  simp [net,column,mapVertices]

variable {G} {a : ℝ}

theorem map_routes (d : W → ℝ) :
    (G.mapVertices e).Routes d a ↔ G.Routes (d ∘ e) a := by
  constructor
  · rintro ⟨f,eq,bd⟩
    exact ⟨f,funext fun v => (G.map_net e f v).symm.trans (congrFun eq _),bd⟩
  rintro ⟨f,eq,bd⟩
  refine ⟨f,?_,bd⟩
  funext v
  obtain ⟨v,rfl⟩ := e.surjective v
  exact (G.map_net e f v).trans (congrFun eq _)

theorem map_fair {s t : V} {S : Finset V} {f : E → ℝ} :
    (G.mapVertices e).Fair (e s) (e t) a (S.map e.toEmbedding) f ↔ G.Fair s t a S f := by
  have law (q : ℝ) : (G.mapVertices e).net f = pair (e s) (e t) q ↔ G.net f = pair s t q := by
    rw [funext_iff,funext_iff,← e.forall_congr_right]
    simp [map_net,pair]
  constructor <;> intro h
  · refine ⟨by simpa [Separates] using h.sep,h.feasible,exists_congr law |>.mp h.conserves,?_⟩
    intro i
    have h := h.across i
    rw [map_cross] at h
    exact h
  refine ⟨by simpa [Separates] using h.sep,h.feasible,exists_congr law |>.mpr h.conserves,?_⟩
  intro i
  rw [map_cross]
  exact h.across i

end GraphAlgorithms.Congestion.Network
