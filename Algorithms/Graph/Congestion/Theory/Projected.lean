import Algorithms.Graph.Congestion.Theory.Variance

/-! Deterministic projected progress. Matchings pay for surviving
vertices and the removed mass pays for its own projection variance. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V : Type} [Fintype V] {w r p : V → ℝ} {K : V → V → ℝ}
  {a : ℝ} {L : Finset V}

def projected (w r p : V → ℝ) := ∑ u, w u * ∑ v, r v * (p u - p v)^2
def travel (K : V → V → ℝ) (p : V → ℝ) := ∑ u, ∑ v, K u v * (p u - p v)^2

theorem projected_bound (hw : ∀ u, 0 ≤ w u) (p : V → ℝ) (a : ℝ) :
    projected w w p ≤ 4*(∑ u, w u)*∑ u, w u*(p u-a)^2 := by
  let f := fun u => (p u-a)^2
  have point (u) : ∑ v, w v * (p u-p v)^2 ≤
      2 * ((∑ v, w v)*f u + ∑ v, w v*f v) := by
    rw [sum_mul,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro v _
    unfold f
    linarith only [mul_nonneg (hw v) (sq_nonneg (p u+p v-2*a))]
  apply (sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (point u) (hw u)).trans
  simp only [mul_add,mul_left_comm (w _) 2,mul_left_comm (w _) (∑ v, w v),
    sum_add_distrib,← mul_sum,← sum_mul]
  unfold f
  exact le_of_eq (by ring)

theorem ProjectionSplit.removed (h : ProjectionSplit w p a L)
    (hw : ∀ u, 0 ≤ w u) (hr : ∀ u, 0 ≤ r u) :
    (∑ v, w v)*(∑ u ∈ L, r u * (p u-a)^2) ≤ 2 * projected r w p := by
  classical
  have point (u) (hu : u ∈ L) :
      (∑ v, w v) * (r u * (p u-a)^2) ≤ 2 * (r u * ∑ v, w v * (p u-p v)^2) := by
    have le : ∑ v, w v ≤ 2 * ∑ v ∈ Lᶜ, w v := by
      linarith [sum_add_sum_compl L w,h.half]
    have pay : (∑ v ∈ Lᶜ, w v)*(p u-a)^2 ≤ ∑ v, w v*(p u-p v)^2 := by
      rw [sum_mul]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Lᶜ) (fun v _ _ =>
        mul_nonneg (hw v) (sq_nonneg _)))
      apply sum_le_sum
      intro v hv
      by_cases z : w v = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (h.separated u hu v (mem_compl.mp hv) z) (hw v)
    have ub := mul_le_mul_of_nonneg_right le (mul_nonneg (hr u) (sq_nonneg (p u-a)))
    linarith only [ub,mul_le_mul_of_nonneg_left pay (hr u)]
  rw [mul_sum,projected,mul_sum]
  exact (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
    mul_nonneg (by norm_num) (mul_nonneg (hr u)
      (sum_nonneg fun v _ => mul_nonneg (hw v) (sq_nonneg _))))

theorem ProjectionSplit.progress (h : ProjectionSplit w p a L)
    (hw : ∀ u, 0 ≤ w u) (le : ∀ u, r u ≤ w u)
    (hk : ∀ u v, 0 ≤ K u v)
    (pay : ∀ u ∈ L, r u * (p u-a)^2 ≤ 24 * ∑ v, K u v*(p u-p v)^2) :
    projected w w p ≤ 16*projected (w-r) w p + 192*(∑ v, w v)*travel K p := by
  have sum : (∑ u ∈ L, r u*(p u-a)^2) ≤ 24*travel K p := by
    rw [travel,mul_sum]
    exact (sum_le_sum pay).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
      mul_nonneg (by norm_num) (sum_nonneg fun v _ => mul_nonneg (hk _ _) (sq_nonneg _)))
  have rem := h.removed hw (r := w-r) (fun u => sub_nonneg.mpr (le u))
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib] at rem
  have dn : 0 ≤ ∑ u, w u := sum_nonneg fun u _ => hw u
  linarith only [projected_bound hw p a,mul_le_mul_of_nonneg_left h.spread dn,
    rem,mul_le_mul_of_nonneg_left sum dn]

end GraphAlgorithms.Congestion
