import Algorithms.Graph.DynamicForest.Theory.Replay
import Algorithms.Graph.Congestion.Theory.Sparse

/-! Run the actual topology events of a matching computation on indexed
preferred paths. Weights here are placeholders. This part of extraction
needs only the topology and root answers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f : E → ℝ} {b r : V → ℝ}

def indexedQueries (G : Network V E) (w : ℕ) (b r : V → ℝ) (f : E → ℝ) :=
  execute w (Fintype.card V) (Index.init (fun _ => 0)) (G.extractEvents b r f)

theorem indexed_queries {w : ℕ} (size : Fintype.card V < 2^w)
    (le : ∀ v, b v - r v ≤ G.net f v) (hb : ∀ u, 0 ≤ b u) (hr : ∀ v, 0 ≤ r v) :
    let out := G.indexedQueries w b r f
    Answers (G.successor f ∅) (G.extractEvents b r f) out.1 ∧
    out.2 ≤ G.pathEdits b r f ∧ out.2 ≤ 3*(G.extract b r f).2*(1+3*w) := by
  have run := runForest_spec (G.empty_forest f) le hb hr (le_refl _)
  have init : (Index.init (fun _ : V => 0)).Valid (G.successor f ∅)
      (fun _ _ => False) (fun _ => 0) := by
    have eq : G.successor f ∅ = fun _ _ => False := by ext; simp [successor]
    rw [eq]
    exact Index.initial _
  have ok := run.2.1.execute_spec init size
  exact ⟨ok.1,ok.2,ok.2.trans (extract_edits size le hb hr)⟩

end GraphAlgorithms.Congestion.Network
