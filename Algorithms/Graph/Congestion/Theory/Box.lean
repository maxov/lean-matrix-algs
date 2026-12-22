import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A least-squares certificate for linear maps on boxes. Applied to incidence
matrices, signs of residuals will give a violated cut whenever routing fails. -/

noncomputable section
namespace GraphAlgorithms.Congestion
open Finset

variable {V I : Type} [Fintype V] [Fintype I]

/-- An improving coordinate direction must hit the boundary at an optimum. -/
private theorem perturb {b q r : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ t * q < 2 * b := by
  let t := min r (b / (q + 1))
  have ht : 0 < t := by unfold t; positivity
  have h := (le_div_iff₀ (by linarith : 0 < q + 1)).mp
    (show t ≤ b / (q+1) from min_le_right _ _)
  exact ⟨t, ht, min_le_left _ _, by linarith⟩

/-- The residual at a closest point exposes the face containing that point.
The sign `s` is either 1 or -1. -/
theorem box_certificate (a : I → V → ℝ) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (d : V → ℝ) :
    ∃ (f : I → ℝ) (p : V → ℝ), (∀ i, |f i| ≤ u i) ∧
      (∀ v, p v = d v - ∑ i, a i v * f i) ∧
      ∀ i (s : ℝ), |s| = 1 → 0 < s * (∑ v, a i v * p v) → s * f i = u i := by
  classical
  let err := fun (f : I → ℝ) v => d v - ∑ i, a i v * f i
  let loss := fun f => ∑ v, (err f v)^2
  have ne : (Set.Icc (-u) u).Nonempty :=
    ⟨0, fun i => neg_nonpos.mpr (hu i), hu⟩
  have cont : Continuous loss := by unfold loss err; fun_prop
  obtain ⟨f, hf, best⟩ := isCompact_Icc.exists_isMinOn ne cont.continuousOn
  have bound (i : I) : |f i| ≤ u i := abs_le.mpr ⟨hf.1 i, hf.2 i⟩
  refine ⟨f, err f, bound, fun _ => rfl, ?_⟩
  intro i s hs h
  have hi : s * f i ≤ u i := (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact bound i)
  by_contra! bad
  obtain ⟨t, ht, small, improve⟩ := perturb h
    (show 0 ≤ ∑ v, (s * a i v)^2 from sum_nonneg fun _ _ => sq_nonneg _)
    (sub_pos.mpr (lt_of_le_of_ne hi bad))
  let g := fun j => f j + if i = j then t * s else 0
  have hg (j : I) : |g j| ≤ u j := by
    by_cases e : i = j
    · subst j
      simp only [g, ite_true, abs_le]
      have := abs_le.mp (bound i)
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with rfl | rfl <;>
        constructor <;> linarith
    simp [g, e, bound]
  have he (v : V) : (err g v)^2 =
      (err f v)^2 - 2*t*s*(a i v * err f v) + t^2*(s * a i v)^2 := by
    have eq : err g v = err f v - a i v * (t*s) := by
      simp [err, g, mul_add, sum_add_distrib, mul_ite, sub_sub]
    rw [eq]
    ring
  have hbest : loss f ≤ loss g :=
    best ⟨fun j => (abs_le.mp (hg j)).1, fun j => (abs_le.mp (hg j)).2⟩
  unfold loss at hbest
  simp_rw [he] at hbest
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hbest
  linarith [mul_lt_mul_of_pos_left improve ht]

end GraphAlgorithms.Congestion
