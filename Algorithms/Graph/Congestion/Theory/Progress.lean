import Algorithms.Graph.Congestion.Theory.SplitFlow

/-! LRW Theorems 5.11–12 and Claim 5.14. The cut-matching outcome
specifies the successful branch of the randomized routine. The estimates
below apply to every such outcome and every legal trimming answer. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

/-- Total vertex weight of the recursive region. -/
def weight (P : V → V) (A : Finset V) := ∑ v ∈ A, G.rootWeight P A v

theorem weight_nonneg (P : V → V) (A : Finset V) : 0 ≤ G.weight P A :=
  sum_nonneg fun v _ => G.degree_nonneg _ v

theorem weight_gap [Fintype V] (unit : ∀ e, 1 ≤ G.cap e) (P : V → V) (A : Finset V) :
    G.weight P A = 0 ∨ 1 ≤ G.weight P A := sum_gap (G.degree_gap unit _) A

theorem child_weight (P : V → V) {A B : Finset V} (sub : B ⊆ A) :
    G.weight P B ≤ (∑ v ∈ B, G.rootWeight P A v) + (G.induced A).cut B := by
  have h := sum_le_sum (s := B) fun v hv => G.root_compare P sub hv
  rw [sum_add_distrib] at h
  have k := (G.induced A).incident_cut B B
  rw [inter_self] at k
  exact h.trans (add_le_add_right k _)

theorem cut_sdiff (A B : Finset V) : (G.induced A).cut (A \ B) = (G.induced A).cut B := by
  apply sum_congr rfl
  intro e _
  by_cases both : G.src e ∈ A ∧ G.dst e ∈ A
  · by_cases s : G.src e ∈ B <;> by_cases t : G.dst e ∈ B <;>
      simp [cross,induced,both.1,both.2,s,t]
  simp [induced,both]

/-- Deterministic part of the cut-matching contract. -/
structure CutMatchingAt [Fintype V] (P : V → V) (A R : Finset V) (φ T B : ℝ) : Prop where
  subset : R ⊆ A
  cost : (G.induced A).cut R ≤
    φ * ((∑ v ∈ R, G.rootWeight P A v) + G.weight P A / (6*T))
  size : 3 * (∑ v ∈ R, G.rootWeight P A v) ≤ 2 * G.weight P A
  outcome : G.weight P A / (6*B) ≤ ∑ v ∈ R, G.rootWeight P A v ∨
    (G.induced A).Mixing (masked (A \ R) (G.rootWeight P A)) (5*T/φ)

/-- The original §5.11 parameters. -/
abbrev CutMatching [Fintype V] (P : V → V) (A R : Finset V) (φ T : ℝ) :=
  G.CutMatchingAt P A R φ T T

theorem CutMatchingAt.original [Fintype V] {G : Network V E} {P : V → V}
    {A R : Finset V} {φ T : ℝ} (cm : G.CutMatchingAt P A R φ T 2) (ht : 2 ≤ T) :
    G.CutMatching P A R φ T :=
  ⟨cm.subset,cm.cost,cm.size,cm.outcome.imp_left fun h =>
    (div_le_div_of_nonneg_left (G.weight_nonneg P A) (by norm_num : (0:ℝ) < 6*2)
      (by linarith : (6:ℝ)*2 ≤ 6*T)).trans h⟩

private theorem progress_numbers {D r b k z φ : ℝ}
    (hp : 0 < φ) (small : φ ≤ 1/24) (hz : 0 ≤ z) (zle : 6*z ≤ D)
    (hr : 0 ≤ r) (size : 3*r ≤ 2*D)
    (cost : k ≤ 2*φ*(r+z) + 3*φ*z)
    (mass : 6*φ*(b-r) ≤ φ*(r+z) + (3/2)*φ*z) :
    b+k ≤ D-z/6 ∧ (z ≤ r → D-r+k ≤ D-z/6) := by
  have vol : 6*(b-r) ≤ r + 5*z/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have charge : k ≤ (2*r+5*z)/24 := by
    linarith [mul_le_mul_of_nonneg_right small (by linarith : 0 ≤ 2*r+5*z)]
  exact ⟨by linarith, fun _ => by linarith⟩

variable [Fintype V] {G} {P : V → V} {A B R : Finset V} {φ T : ℝ}

/-- A child which is not finalized contracts by at least 1/(36T). -/
theorem CutMatchingAt.progress {N : ℝ} (cm : G.CutMatchingAt P A R φ N T) (hn : T ≤ N)
    (trim : G.Trimmed P A R B φ (1/(4*T)))
    (hp : 0 < φ) (small : φ ≤ 1/24) (ht : 1 ≤ T) :
    G.weight P B ≤ (1-1/(36*T)) * G.weight P A ∧
    (G.weight P (A \ B) ≤ (1-1/(36*T)) * G.weight P A ∨
      (G.induced A).Mixing
        (masked (A \ B) (G.rootWeight P A) + masked (A \ B) ((G.induced A).incident B))
        (2+(1+24*φ)*(5*N/φ))) := by
  let D := G.weight P A
  let z := D / (6*T)
  let d := G.rootWeight P A
  let r := ∑ v ∈ R, d v
  let b := ∑ v ∈ B, d v
  let k := (G.induced A).cut B
  have tp : 0 < T := by linarith
  have dn : 0 ≤ D := G.weight_nonneg P A
  have zn : 0 ≤ z := by unfold z; positivity
  have dz : z * (6*T) = D := div_mul_cancel₀ _ (by positivity)
  have zl : 6*z ≤ D := by nlinarith
  have rn : 0 ≤ r := sum_nonneg fun v _ => G.degree_nonneg _ v
  have t : 1/(4*T)*φ*D = (3/2)*φ*z := by unfold z; field_simp; ring
  have target : (1-1/(36*T))*D = D-z/6 := by unfold z; field_simp; ring
  have bounds : k ≤ 2 * (G.induced A).cut R + 2*(1/(4*T))*φ*D ∧
      6*φ*(∑ v ∈ B \ R, d v) ≤ (G.induced A).cut R + 1/(4*T)*φ*D := trim.bounds
  rw [sum_sdiff_eq_sub trim.contains] at bounds
  have cost : (G.induced A).cut R ≤ φ * (r+z) :=
    cm.cost.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_left dn (by positivity : 0 < 6*T) (by linarith)) _) hp.le)
  obtain ⟨left,right⟩ := progress_numbers (b := b) (k := k) hp small zn zl rn cm.size
    (by linarith) (by unfold b r at *; linarith)
  rw [show (1-1/(36*T))*G.weight P A = _ from target]
  refine ⟨(G.child_weight P trim.subset).trans left,?_⟩
  rcases cm.outcome with big|mix
  · left
    have q := G.child_weight P (show A \ B ⊆ A from sdiff_subset)
    rw [cut_sdiff,sum_sdiff_eq_sub trim.subset] at q
    have rb : r ≤ b := sum_le_sum_of_subset_of_nonneg trim.contains (fun v _ _ => G.degree_nonneg _ v)
    exact q.trans (le_trans (add_le_add_left (sub_le_sub_left rb D) k) (right big))
  exact .inr (trim.sends.mixing hp.le trim.contains mix)

end GraphAlgorithms.Congestion.Network
