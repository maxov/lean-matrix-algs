import Algorithms.Graph.Congestion.Theory.FairStar

/-! A fair-cut call on A minus the source region. The residual graph
after cutting has no edges to previously removed vertices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E]
  (G : Network V E) (P : V → V) (A R : Finset V) (ε φ γ : ℝ)

def trimSpokes := G.spokes (A \ R) P γ (G.trimSource P A R ε φ) (G.trimSink P A R φ)

variable {ε φ γ}

theorem trim_nonneg (he : 0 ≤ ε) (hp : 0 ≤ φ) (hg : 0 ≤ γ) :
    ∀ i v, v ∈ A \ R → 0 ≤ G.trimSpokes P A R ε φ γ i v := by
  rintro (_|(_|_)) v hv
  · exact mul_nonneg hg (G.degree_nonneg _ _)
  · change 0 ≤ G.trimSink P A R φ v
    rw [trimSink,ite_eq_right (mem_sdiff.mp hv).2]
    exact mul_nonneg (by positivity) (G.degree_nonneg _ _)
  exact add_nonneg (G.trimSupply_nonneg _ _ _) (mul_nonneg (mul_nonneg he hp) (G.degree_nonneg _ _))

variable [Fintype V] {G P A R} {ps : List (V → V)} {κ : ℝ}

def callFactor (φ κ ε γ : ℝ) :=
  trimFactor φ κ ε 0 + γ * (κ+2 + (threshold φ κ + 1))

/-- Bound all three spokes together, including the increased boundary
of A minus the removed region. -/
theorem BoundaryFlow.trim_call (flow : G.BoundaryFlow (last id ps) A κ)
    (hp : 0 ≤ φ) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hg : 0 ≤ γ) (R : Finset V) :
    let T := R ∪ G.removed A R φ κ (levels id ps)
    let c := G.trimSpokes (last id ps) A T ε φ γ
    ∀ Q ∈ levels id ps, ∀ x, (∑ i, ∑ v ∈ block Q x ∩ (A \ T), c i v) ≤
      callFactor φ κ ε γ * G.cut (block Q x) := by
  let P := last id ps
  let D := G.prune (G.trimSupply A R) (threshold φ κ) (levels id ps)
  let T := R ∪ D ∩ A
  let c := G.trimSpokes P A T ε φ γ
  dsimp only
  intro Q hq x
  let S := block Q x
  have mono : S ∩ (A \ T) ⊆ S ∩ A := inter_subset_inter (Subset.refl _) sdiff_subset
  have both : ∑ v ∈ S ∩ (A \ T), c source v + ∑ v ∈ S ∩ (A \ T), c sink v ≤
      trimFactor φ κ ε 0 * G.cut S := by
    have b := flow.trim_compatible hp hk he (le_refl 0) R Q hq x
    dsimp only at b
    rw [zero_mul,add_zero] at b
    refine le_trans (add_le_add (sum_le_sum_of_subset_of_nonneg mono ?_)
      (sum_le_sum_of_subset_of_nonneg mono ?_)) b
    · intro v _ _
      exact add_nonneg (G.trimSupply_nonneg _ _ _) (mul_nonneg (mul_nonneg he hp) (G.degree_nonneg _ _))
    intro v _ _
    change 0 ≤ G.trimSink P A T φ v
    unfold trimSink
    split; exacts [le_rfl,mul_nonneg (by positivity) (G.degree_nonneg _ _)]
  have two : 2 ≤ threshold φ κ := by unfold threshold; nlinarith
  have z : ∑ v ∈ S ∩ (A \ T), G.trimSupply A T v ≤ (threshold φ κ + 1) * G.cut S := by
    have m := sum_le_sum_of_subset_of_nonneg (s := S ∩ (A \ T)) (t := S)
      inter_subset_left (f := G.trimSupply A T) (fun v _ _ => G.trimSupply_nonneg _ _ _)
    exact m.trans ((sum_le_sum fun v _ => G.trimSupply_le A R D v).trans (G.prune_bound _ two hq x))
  have old : ∑ v ∈ S ∩ (A \ T), G.rootWeight P A v ≤ (κ+2) * G.cut S :=
    (sum_le_sum_of_subset_of_nonneg mono (fun v _ _ => G.degree_nonneg _ v)).trans
      (flow.local_bounds hq x).2
  have total := sum_le_sum (s := S ∩ (A \ T)) fun v hv =>
    G.shrink_root P A T (mem_inter.mp hv).2
  rw [sum_add_distrib] at total
  have root : (∑ v ∈ S ∩ (A \ T), c none v) ≤
      γ * (κ+2 + (threshold φ κ + 1)) * G.cut S := by
    change (∑ v ∈ S ∩ (A \ T), γ * G.rootWeight P (A \ T) v) ≤ _
    rw [← mul_sum,mul_assoc γ,add_mul]
    exact mul_le_mul_of_nonneg_left (total.trans (add_le_add old z)) hg
  rw [Fintype.sum_option,Fintype.sum_bool,callFactor,add_mul,add_comm _ (γ * _ * _)]
  exact add_le_add root both

end GraphAlgorithms.Congestion.Network
