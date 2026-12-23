import Applications.Cut.Nonuniform.Relaxation.Theory.Matrix

/-!
A quantitative alternative for the zero-cost case. If every cut carrying
demand has a positive capacity edge, coarea applied to the distance from
one endpoint controls the length of each demand pair.
-/

open Finset
namespace SC

variable {V : Type} [Fintype V] {C D d : V → V → ℝ}

variable [DecidableEq V]

private theorem cut_capacity_lower (hc : ∀ x y, 0 ≤ C x y) {c : ℝ}
    (hmin : ∀ x y, 0 < C x y → c ≤ C x y) (S : Finset V)
    (hne : cost C (cut S) ≠ 0) : c ≤ cost C (cut S) := by
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hp := lt_of_le_of_ne (hc x y) (left_ne_zero_of_mul hy).symm
  have hone : cut S x y = 1 := by
    have h := right_ne_zero_of_mul hy
    unfold cut at h ⊢
    split <;> simp_all
  have h := entry_le_cost hc (cut_nonneg S) x y
  rw [hone, mul_one] at h
  exact (hmin x y hp).trans h

/-- Every cut separating the endpoints has capacity at least `c`.
Apply the same bound to the distance profile by linearity. -/
private theorem endpoint_lower (hc : ∀ x y, 0 ≤ C x y) (hd : Valid d)
    (x y : V) {c : ℝ} (hcut : ∀ S : Finset V, c * cut S x y ≤ cost C (cut S)) :
    c * d x y ≤ cost C d := by
  obtain ⟨w, hw, he⟩ := weighted_coarea (d x)
  let W := fun u v => if u = x then if v = y then (1 : ℝ) else 0 else 0
  have hW (e : V → V → ℝ) : cost W e = e x y := by
    simp [cost, W, ite_mul, sum_ite_irrel]
  have hxy := he W
  simp only [hW, hd.self, zero_sub, abs_neg, abs_of_nonneg (hd.nonneg x y)] at hxy
  calc
    c * d x y = ∑ S, w S * (c * cut S x y) := by
      rw [hxy, mul_sum]
      exact sum_congr rfl fun S _ => mul_left_comm _ _ _
    _ ≤ ∑ S, w S * cost C (cut S) :=
      sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hcut S) (hw S)
    _ = cost C (fun u v => |d x u - d x v|) := (he C).symm
    _ ≤ cost C d := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (hc u v)
      · linarith only [hd.tri x v u, hd.symm u v]
      · linarith only [hd.tri x u v]

/-- Either a positive-demand cut has zero capacity, or the normalized
relaxation costs at least the smallest positive capacity bound divided
by total demand. No attainment of the infimum is assumed. -/
theorem zero_or_lower (C D : V → V → ℝ) (hc : ∀ x y, 0 ≤ C x y)
    (hw : ∀ x y, 0 ≤ D x y) (hD : ∃ x y, x ≠ y ∧ 0 < D x y)
    (c : ℝ) (hpos : 0 < c) (hmin : ∀ x y, 0 < C x y → c ≤ C x y) :
    (∃ S : Finset V, 0 < cost D (cut S) ∧ cost C (cut S) = 0) ∨
      c / cost D (fun _ _ => 1) ≤ sdpValue C D := by
  by_cases hz : ∃ S : Finset V, 0 < cost D (cut S) ∧ cost C (cut S) = 0
  · exact Or.inl hz
  right
  obtain ⟨S, hS⟩ := demand_cut hw hD
  have htotal : 0 < cost D (fun _ _ => 1) := by
    obtain ⟨x, y, _, hp⟩ := hD
    exact lt_of_lt_of_le (by simpa using hp)
      (entry_le_cost hw (d := fun _ _ => 1) (fun _ _ => zero_le_one) x y)
  refine le_csInf ⟨_, _, normalized_cut_feasible D S hS, rfl⟩ ?_
  rintro _ ⟨e, he, rfl⟩
  have hpair (x y : V) (hp : 0 < D x y) : c * e x y ≤ cost C e := by
    refine endpoint_lower hc he.1 x y fun T => ?_
    rcases (cut_nonneg T x y).eq_or_lt with hzero | hsep
    · rw [← hzero, mul_zero]
      exact cost_nonneg hc (cut_nonneg T)
    have hT := (mul_pos hp hsep).trans_le (entry_le_cost hw (cut_nonneg T) x y)
    have hle : cut T x y ≤ 1 := by unfold cut; split <;> norm_num
    exact (mul_le_of_le_one_right hpos.le hle).trans
      (cut_capacity_lower hc hmin T fun h => hz ⟨T, hT, h⟩)
  apply (div_le_iff₀' htotal).mpr
  calc
    c = c * cost D e := by rw [he.2.1, mul_one]
    _ ≤ cost D (fun _ _ => 1) * cost C e := by
      change c * (∑ x, ∑ y, D x y * e x y) ≤ (∑ x, ∑ y, D x y * 1) * cost C e
      simp only [mul_sum, sum_mul, mul_one]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rcases (hw x y).eq_or_lt with hzero | hp
      · simp [← hzero]
      · rw [mul_left_comm c]
        exact mul_le_mul_of_nonneg_left (hpair x y hp) hp.le

end SC
