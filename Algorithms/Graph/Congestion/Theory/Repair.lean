import Algorithms.Graph.Congestion.Theory.Supply

/-! A replacement for the invocation of (⋆) in LRW Claim B.1. Run
trimming on R enlarged by the pruned set. The source includes s₀.
The original two numerical output bounds survive lifting the answer. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {A : Finset V} {ps : List (V → V)} {κ φ ε γ : ℝ}

def trimFactor (φ κ ε γ : ℝ) := threshold φ κ + 1 + ((ε+12)*φ+γ)*(κ+2)

theorem BoundaryFlow.trim_compatible (flow : G.BoundaryFlow (last id ps) A κ)
    (hp : 0 ≤ φ) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hg : 0 ≤ γ) (R : Finset V) :
    let T := R ∪ G.removed A R φ κ (levels id ps)
    G.Compatible A γ (G.trimSource (last id ps) A T ε φ)
      (G.trimSink (last id ps) A T φ) (levels id ps) (trimFactor φ κ ε γ) := by
  let D := G.prune (G.trimSupply A R) (threshold φ κ) (levels id ps)
  let T := R ∪ D ∩ A
  let P := last id ps
  have two : 2 ≤ threshold φ κ := by unfold threshold; nlinarith
  have comp := flow.compatible (a := (ε+12)*φ)
    (s := fun v => ε * φ * G.rootWeight P A v) (t := G.trimSink P A T φ)
    (by positivity) hg (by
      intro v _
      have nn : 0 ≤ G.rootWeight P A v := G.degree_nonneg _ v
      unfold trimSink
      split <;> linarith [mul_nonneg hp nn])
  dsimp only
  intro Q hq x
  dsimp only
  have src : ∑ v ∈ block Q x ∩ A, G.trimSupply A T v ≤
      (threshold φ κ + 1) * G.cut (block Q x) := by
    have small := sum_le_sum_of_subset_of_nonneg (s := block Q x ∩ A) (t := block Q x)
      inter_subset_left (f := G.trimSupply A T) (fun v _ _ => G.trimSupply_nonneg _ _ _)
    exact small.trans ((sum_le_sum fun v _ => G.trimSupply_le A R D v).trans
      (G.prune_bound _ two hq x))
  have b := comp Q hq x
  dsimp only at b
  unfold trimSource
  rw [sum_add_distrib,trimFactor,add_mul]
  refine le_trans ?_ (add_le_add src b)
  simp only [add_assoc]
  exact le_rfl

/-- Cost and volume bounds used to lift a trimming result from a larger R.
Both mixing and the residual flow concern the unchanged surviving set. -/
def TrimBounds (G : Network V E) (P : V → V) (A R B : Finset V) (φ ε : ℝ) : Prop :=
  let d := G.rootWeight P A
  let H := G.induced A
  H.cut B ≤ 2 * H.cut R + 2*ε*φ * (∑ v ∈ A, d v) ∧
    6*φ * (∑ v ∈ B \ R, d v) ≤ H.cut R + ε*φ * (∑ v ∈ A, d v)

theorem BoundaryFlow.lift_trim (flow : G.BoundaryFlow (last id ps) A κ)
    (hp : 0 ≤ φ) (R B : Finset V) :
    let U := G.removed A R φ κ (levels id ps)
    let P := last id ps
    G.TrimBounds P A (R ∪ U) B φ ε →
      G.TrimBounds P A R (U ∪ B) φ ε ∧ A \ (R ∪ (U ∪ B)) = A \ ((R ∪ U) ∪ B) := by
  let U := G.removed A R φ κ (levels id ps)
  let d := G.rootWeight (last id ps) A
  have nn (v : V) : 0 ≤ d v := G.degree_nonneg _ v
  have savings := flow.savings hp R
  change (G.induced A).cut (R ∪ U) + (G.induced A).cut U + 6*φ*(∑ v ∈ U, d v) ≤ _ at savings
  dsimp only
  rintro ⟨cut,vol⟩
  refine ⟨⟨?_,?_⟩, by rw [union_assoc]⟩
  · have mono := (G.induced A).cut_union U B
    have lo := (G.induced A).cut_nonneg U
    have h : 0 ≤ 6*φ*(∑ v ∈ U, d v) :=
      mul_nonneg (by positivity) (sum_nonneg fun v _ => nn v)
    unfold U d at *
    linarith
  have sub : (U ∪ B) \ R ⊆ U ∪ (B \ (R ∪ U)) := by intro v; simp; tauto
  have b : (∑ v ∈ (U ∪ B) \ R, d v) ≤ (∑ v ∈ U, d v) + ∑ v ∈ B \ (R ∪ U), d v := by
    refine (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => nn v)).trans ?_
    have eq := sum_union_inter (s₁ := U) (s₂ := B \ (R ∪ U)) (f := d)
    exact eq ▸ le_add_of_nonneg_right (sum_nonneg fun v _ => nn v)
  have h := mul_le_mul_of_nonneg_left b (show 0 ≤ 6*φ by positivity)
  have lo := (G.induced A).cut_nonneg U
  unfold U d at *
  linarith

end GraphAlgorithms.Congestion.Network
