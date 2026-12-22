import Algorithms.Graph.Congestion.Theory.FairStar

/-! Black-box interface to LRW Theorem 5.9. Each call receives the
actual earlier partitions, so the oracle may exploit their restrictions
to the retained vertices. It must always return a fair pair. Efficiency
is a separate obligation on calls equipped with an approximator. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network

class FairRoutine (V E : Type) [DecidableEq V] [Fintype V] [Fintype E] where
  solve (G : Network V E) (ps : List (V → V)) (U : Finset V) (c : Option Bool → V → ℝ)
    (nn : ∀ i v, v ∈ U → 0 ≤ c i v) (a : ℝ) (lo : 1 ≤ a) (hi : a ≤ 2) :
    {z : Finset (V ⊕ Option Bool) × (E ⊕ Option Bool × V → ℝ) //
      (G.attach U c nn).Fair (.inr source) (.inr sink) a z.1 z.2}

/-- A mathematical reference implementation obtained from max-flow/min-cut. -/
instance (priority := low) referenceRoutine {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] :
    FairRoutine V E where
  solve G _ U c nn a lo _ := by
    have h := (G.attach U c nn).exists_fair (s := .inr source) (t := .inr sink)
      (by simp [source,sink]) lo
    exact ⟨(h.choose,h.choose_spec.choose),h.choose_spec.choose_spec⟩

end GraphAlgorithms.Congestion.Network
