import Applications.Discrepancy.Curvature.Theory.Clip

/-!
# Weighted caps

The grid construction replaces each nonzero eigenvalue by a finite probability
distribution on rational grid values. On the kernel every weight is zero.
These proofs cover both cases by allowing total mass at most one. The cap
is taken before averaging. This distinction matters for the slope bounds.
-/

namespace MatrixDiscrepancy.WeightedCap
noncomputable section

variable {κ : Type*}

/-- The weighted estimate in one eigendirection. -/
def cost (s : Finset κ) (w v : κ → ℝ) (p : ℕ) (x r : ℝ) :=
  ∑ k ∈ s, w k * min (v k * x + p * r * v k ^ 2) |v k|

/-- The mean of the retained grid values. Capped values contribute zero. -/
def slopeX (s : Finset κ) (w v : κ → ℝ) (p : ℕ) (x r : ℝ) :=
  ∑ k ∈ s, w k * Clip.slope p x r (v k)

/-- The scale coefficient uses the second moment of the retained values. -/
def slopeU (s : Finset κ) (w v : κ → ℝ) (p : ℕ) (x r : ℝ) :=
  (p : ℝ) * ∑ k ∈ s, w k * Clip.slope p x r (v k) ^ 2

variable {s : Finset κ} {w v : κ → ℝ} {p : ℕ} {x r : ℝ}

lemma cost_eq (s : Finset κ) (w v : κ → ℝ) (p : ℕ) (x r : ℝ) :
    cost s w v p x r = ∑ k ∈ s, w k * Clip.cap p x r (v k) := by
  unfold cost Clip.cap
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (v k) x]

lemma continuous_cost (s : Finset κ) (w v : κ → ℝ) (p : ℕ) :
    Continuous (fun z : ℝ × ℝ => cost s w v p z.1 z.2) := by
  unfold cost
  fun_prop

/-- The lower bound uses only the first moment. -/
lemma lower (hw : ∀ k ∈ s, 0 ≤ w k) (hp : 0 < p)
    (hx : |x| ≤ 1) (hr : 0 < r) :
    x * (∑ k ∈ s, w k * v k) ≤ cost s w v p x r := by
  rw [cost_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (Clip.cap_lower (Nat.cast_pos.mpr hp) hx hr (v k)) (hw k hk)

/-- The extra variance due to the grid enters only through the second moment. -/
lemma upper (hw : ∀ k ∈ s, 0 ≤ w k) :
    cost s w v p x r ≤ x * (∑ k ∈ s, w k * v k) +
      ((p:ℝ) * r) * ∑ k ∈ s, w k * v k ^ 2 := by
  rw [cost_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_left_comm x, mul_left_comm ((p:ℝ) * r), ← mul_add]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw k hk)

/-- The missing mass may be placed at zero. This Cauchy-Schwarz argument
works even when the mass is zero and involves no division by it. -/
lemma mean_sq_le_second (hw : ∀ k ∈ s, 0 ≤ w k) (hm : ∑ k ∈ s, w k ≤ 1)
    (a : κ → ℝ) :
    (∑ k ∈ s, w k * a k) ^ 2 ≤ ∑ k ∈ s, w k * a k ^ 2 := by
  have hg : ∀ k ∈ s, 0 ≤ w k * a k ^ 2 :=
    fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)
  calc
    _ ≤ (∑ k ∈ s, w k) * ∑ k ∈ s, w k * a k ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw hg (fun k _ => le_of_eq (by ring))
    _ ≤ _ := mul_le_of_le_one_left (Finset.sum_nonneg hg) hm

lemma slope_bounds (hw : ∀ k ∈ s, 0 ≤ w k) (hm : ∑ k ∈ s, w k ≤ 1)
    (hp : 0 < p) (hx : |x| ≤ 1) (hr : 0 < r) :
    0 ≤ slopeU s w v p x r ∧
    (p:ℝ) * (slopeX s w v p x r) ^ 2 ≤ slopeU s w v p x r ∧
    slopeU s w v p x r ≤ 4 / ((p:ℝ) * r ^ 2) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  unfold slopeU slopeX
  refine ⟨mul_nonneg hp'.le (Finset.sum_nonneg fun k hk =>
    mul_nonneg (hw k hk) (sq_nonneg _)),
    mul_le_mul_of_nonneg_left (mean_sq_le_second hw hm _) hp'.le, ?_⟩
  calc
    _ ≤ (∑ k ∈ s, w k) * (4 / ((p:ℝ) * r ^ 2)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (Clip.slope_bound hp' hx hr _) (hw k hk)
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hm

/-- Fix the cheaper branch at the base point at each grid value.
The same slopes work for all trial points, including those across a tie. -/
lemma majorant (hw : ∀ k ∈ s, 0 ≤ w k) (y z : ℝ) :
    cost s w v p y z ≤ cost s w v p x r +
      ((y-x) * slopeX s w v p x r + (z-r) * slopeU s w v p x r) := by
  unfold slopeX slopeU
  rw [cost_eq, cost_eq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  refine (mul_le_mul_of_nonneg_left (Clip.cap_majorant p x r y z (v k)) (hw k hk)).trans ?_
  exact le_of_eq (by ring)

/-- In an eigendirection with zero mass the cost and both slopes vanish. -/
lemma zero_weights (hw : ∀ k ∈ s, w k = 0) :
    cost s w v p x r = 0 ∧ slopeX s w v p x r = 0 ∧ slopeU s w v p x r = 0 := by
  unfold cost slopeX slopeU
  exact ⟨Finset.sum_eq_zero (fun k hk => by rw [hw k hk, zero_mul]),
    Finset.sum_eq_zero (fun k hk => by rw [hw k hk, zero_mul]),
    by rw [Finset.sum_eq_zero (fun k hk => by rw [hw k hk, zero_mul]), mul_zero]⟩

/-- Simultaneous guarantees for the two slopes, including the kernel. -/
theorem slopes_with_support (s : Finset κ) (w v : κ → ℝ) (p : ℕ) (x r : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hm : ∑ k ∈ s, w k ≤ 1)
    (hp : 0 < p) (hx : |x| ≤ 1) (hr : 0 < r) :
    ∃ X U : ℝ, 0 ≤ U ∧ (p:ℝ) * X^2 ≤ U ∧ U ≤ 4 / ((p:ℝ) * r^2) ∧
      ((∀ k ∈ s, w k = 0) → X = 0 ∧ U = 0) ∧
      ∀ y z : ℝ, cost s w v p y z ≤ cost s w v p x r +
        ((y-x) * X + (z-r) * U) := by
  obtain ⟨hu, hxu, hc⟩ := slope_bounds (v := v) hw hm hp hx hr
  exact ⟨slopeX s w v p x r, slopeU s w v p x r, hu, hxu, hc,
    fun h => (zero_weights h).2, majorant hw⟩

/-- Support-free form of the same estimate. -/
theorem slopes (s : Finset κ) (w v : κ → ℝ) (p : ℕ) (x r : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hm : ∑ k ∈ s, w k ≤ 1)
    (hp : 0 < p) (hx : |x| ≤ 1) (hr : 0 < r) :
    ∃ X U : ℝ, 0 ≤ U ∧ (p:ℝ) * X^2 ≤ U ∧ U ≤ 4 / ((p:ℝ) * r^2) ∧
      ∀ y z : ℝ, cost s w v p y z ≤ cost s w v p x r +
        ((y-x) * X + (z-r) * U) := by
  obtain ⟨X, U, hu, hxu, hc, _, h⟩ := slopes_with_support s w v p x r hw hm hp hx hr
  exact ⟨X, U, hu, hxu, hc, h⟩

end
end MatrixDiscrepancy.WeightedCap
