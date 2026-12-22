import Algorithms.Graph.FairFlow.Theory.Normalize
import Algorithms.Graph.FairFlow.Construction

/-! Construct on the normalized graph, then evaluate the family with
the original units and the original vertex type. The COO programs
receive the encoded tables and the respective input vectors. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  [DecidableEq E] (G : Network V E)

theorem sampled_room (t : G.Sample) :
    4*memberships univ (G.sampled t) + Fintype.card V + 6 < 2^fairWidth G.autoBits := by
  rw [G.sampled_size]
  have fit := G.normalized_input.room univ
  rw [regionSize,records_total,Nat.add_mul,Nat.mul_add G.autoBits] at fit
  rw [Nat.add_mul]
  omega

theorem sampled_evaluates :
    let b := G.autoBits
    let K := qualityBound b (confidence b b)
    let w := fairWidth b
    SC.risk (fun t : G.Sample =>
      let ps := G.sampled t
      G.solverGraph.computedCalls b t ∧ memberships univ ps = (b+1)*Fintype.card V ∧
        G.Approximates ps K ∧ K ≤ 2^56*(b:ℝ)^7 ∧ G.Evaluates ps K w) ≤ 1/2^b := by
  apply le_trans _ G.sampled_approximator
  apply SC.risk_mono
  rintro t ⟨ok,good,le⟩
  refine ⟨ok,G.sampled_size t,good,le,good.evaluates (by unfold fairWidth; omega) ?_⟩
  exact G.sampled_room t

end GraphAlgorithms.Congestion.Network
