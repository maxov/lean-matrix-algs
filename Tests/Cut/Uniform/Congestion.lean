import Applications.Cut.Uniform.Reference.Theory.Generated

/-! Clients of the bottom-up hierarchy and its sparse layout. -/
noncomputable section
namespace UniformCut.Checks
open GraphAlgorithms.Congestion Finset Routing.Partitions

/-- Opposite orientations, a parallel edge, a loop, and an isolated vertex. -/
private def net : GraphAlgorithms.Congestion.Network (Fin 3) (Fin 3) :=
  ⟨![0,1,1], ![1,0,1], ![2,3,7], by intro e; fin_cases e <;> norm_num⟩

example : net.cut {0} = 5 := by
  norm_num [GraphAlgorithms.Congestion.Network.cut,GraphAlgorithms.Congestion.Network.cross,
    net,Fin.sum_univ_succ]

example : ∃ ps : List (Fin 3 → Fin 3), ps.length = 6 ∧
    ∀ d, (∀ P ∈ levels id ps, net.Tests P d) → net.Routes d (quality 7 72 3) := by
  have h := net.exists_approximator (b := 6) (by decide)
    (by intro e; fin_cases e <;> norm_num [net]) (by norm_num [net,Fin.sum_univ_succ])
  norm_num at h ⊢
  exact h

/-- A terminal level and empty fibres cannot issue prices. -/
example (x : Fin 3) : owner [fun _ => 0] 0 x = none := by
  have full : block (fun _ : Fin 3 => 0) 0 = univ := by ext; simp
  simp [owner,valid,full]

/-- The proof supports a vanishing boundary without a nonzero denominator. -/
example (P : Fin 3 → Fin 3) (d : Fin 3 → ℝ) (h : net.Tests P d)
    (v : Fin 3) (hz : net.degree P v = 0) : net.spread P d v = 0 :=
  abs_nonpos_iff.mp (((net.spread_spec h).2 v).trans hz.le)

private theorem input : net.Input 8 := by
  refine ⟨by decide,?_,?_,?_⟩
  · intro e
    fin_cases e <;> norm_num [net]
  · norm_num
  norm_num [net,Fin.sum_univ_succ]

/-- The tape construction handles an isolated vertex without assuming connectivity. -/
example :
    let c := GraphAlgorithms.Congestion.Network.confidence 8 8
    SC.risk (fun t => ∀ d, (∀ R ∈ levels id (net.generate 8 c t).1, net.Tests R d) →
      net.Routes d (GraphAlgorithms.Congestion.Network.qualityBound 8 c)) ≤ 1/2^8 := by
  apply le_trans _ (input.randomized 8)
  exact SC.risk_mono fun _ h => h.2.2

end UniformCut.Checks
