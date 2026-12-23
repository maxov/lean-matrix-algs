import Algorithms.Graph.Congestion.Theory.Estimate

/-! Tests of an all-demand approximator separate vertices. This holds
even on networks with isolated vertices and for arbitrary row labels. -/
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {K : ℝ}

theorem Approximates.separates (h : G.Approximates ps K) {x y : V} (ne : x ≠ y) :
    ∃ P ∈ ps, P x ≠ P y := by
  by_contra! same
  let d := fun v : V => (if v = x then (1:ℝ) else 0) - (if v = y then 1 else 0)
  have zero : G.Below ps d 0 := by
    intro P mem a
    simp [d, sum_sub_distrib, mem_block, same P mem]
  obtain ⟨f,eq,bd⟩ := h.upper d 0 le_rfl zero
  have z (e : E) : f e = 0 := by simpa using bd e
  have := congrFun eq x
  simp [net,z,d,ne] at this

theorem Approximates.routes (h : G.Approximates ps K) (d : V → ℝ)
    (pass : ∀ P ∈ ps, G.Tests P d) : G.Routes d K := by
  simpa only [one_mul] using h.upper d 1 zero_le_one
    (fun P mem x => by simpa only [one_mul] using pass P mem x)

end GraphAlgorithms.Congestion.Network
