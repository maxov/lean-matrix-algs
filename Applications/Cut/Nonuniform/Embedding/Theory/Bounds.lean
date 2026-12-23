import Applications.Cut.Nonuniform.Embedding.Theory.Local
import Applications.Cut.Nonuniform.Embedding.Theory.Moments

/-!
# Combining the estimates across scales

Short radii are controlled by the error relative to the original projection.
For larger radii the logarithmic growth terms sum to at most the log of the
number of points. One of the short radii also witnesses separation.
-/

noncomputable section
open Finset
namespace SC

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {d : V → V → ℝ} {v : V → I → ℝ}

private theorem growth_nonneg_bound (hd : Valid d) (x : V) {r : ℝ} (hr : 0 < r) :
    0 ≤ growth d x r := by
  have hp : 0 < ((ball d x r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (ball_ne hd x hr.le)
  have sub : ball d x r ⊆ ball d x (7*r) := by
    intro z hz
    rw [in_ball] at hz ⊢
    linarith
  apply Real.log_nonneg
  exact (one_le_div hp).mpr (by exact_mod_cast card_le_card sub)

/-- Small radii admit a uniform bound from the mean squared error. -/
theorem fine_bound (hv : ∀ x y, energy (v x - v y) = d x y)
    {r : ℝ} {F : V → (I → Bool) → ℝ} (hF : AtScale d v r F) (x y : V)
    (hr : r < d x y) :
    av (fun ε => (F x ε - F y ε)^2) ≤ 98 * d x y := by
  have pair (a b u w : ℝ) : (a-b)^2 ≤ 2*(u-w)^2 + 4*(a-u)^2 + 4*(b-w)^2 := by
    linarith only [sq_nonneg (a-b-2*(u-w)), sq_nonneg (a-u+(b-w))]
  have hs := proj_sq (v x - v y)
  simp only [proj_sub, hv] at hs
  have hm := av_mono (fun ε => pair (F x ε) (F y ε) (proj (v x) ε) (proj (v y) ε))
  simp only [av_add, av_mul, hs] at hm
  linarith only [hm, hF.error x, hF.error y, hr]

private theorem half_le_log_card (V : Type) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    1 / 2 ≤ Real.log (Fintype.card V : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  refine le_trans ?_ (Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (by exact_mod_cast hn))
  linarith

/-- The sum of the squared increments is bounded by the metric squared
times a logarithmic factor. -/
theorem scales_upper (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (R : Finset ℝ) (hpos : ∀ r ∈ R, 0 < r)
    (hfine : ∀ h : ℝ, 0 ≤ h → ∑ r ∈ R.filter (fun r => r < h), r ≤ 2*h)
    (hlog : ∀ x, ∑ r ∈ R, growth d x r ≤ Real.log (Fintype.card V : ℝ))
    (H : ℝ → V → (I → Bool) → ℝ) (hh : ∀ r ∈ R, AtScale d v r (H r))
    (hn : 2 ≤ Fintype.card V) (x y : V) :
    (∑ r ∈ R, r * av (fun ε => (H r x ε - H r y ε)^2)) ≤
      (36 * Real.sqrt (Real.log (Fintype.card V : ℝ)))^2 * d x y ^2 := by
  have hxy := hd.nonneg x y
  calc
    _ ≤ ∑ r ∈ R, ((if r < d x y then r else 0) * (98 * d x y) +
        896 * (d x y)^2 * growth d x r) := by
      refine sum_le_sum fun r hr => ?_
      by_cases h : r < d x y
      · rw [ite_eq_left h]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (fine_bound hv (hh r hr) x y h) (hpos r hr).le)
          (mul_nonneg (by positivity) (growth_nonneg_bound hd x (hpos r hr)))
      · rw [ite_eq_right h, zero_mul, zero_add]
        exact (hh r hr).slow x y (le_of_not_gt h)
    _ = (∑ r ∈ R.filter (fun r => r < d x y), r) * (98 * d x y) +
        896 * (d x y)^2 * ∑ r ∈ R, growth d x r := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_filter]
    _ ≤ (2 * d x y) * (98 * d x y) +
        896 * (d x y)^2 * Real.log (Fintype.card V : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right (hfine _ hxy) (by positivity))
        (mul_le_mul_of_nonneg_left (hlog x) (by positivity))
    _ ≤ _ := by
      have hl := half_le_log_card V hn
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Real.log (Fintype.card V : ℝ))]
      linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (d x y)), sq_nonneg (d x y)]

/-- At a radius comparable to the distance, the two smoothing errors use
at most half the lower bound for the original sign projection. -/
theorem scale_witness (hv : ∀ x y, energy (v x - v y) = d x y)
    (R : Finset ℝ)
    (cover : ∀ x y, 0 < d x y → ∃ r ∈ R, d x y / 32768 < r ∧ r ≤ d x y / 4096)
    (H : ℝ → V → (I → Bool) → ℝ) (hh : ∀ r ∈ R, AtScale d v r (H r))
    (x y : V) (hxy : 0 < d x y) :
    ∃ r ∈ R, r ≤ d x y / 4096 ∧ d x y / 2048 ≤ Real.sqrt r * av (fun ε => |H r x ε - H r y ε|) := by
  obtain ⟨r, hr, hlo, hhi⟩ := cover x y hxy
  refine ⟨r, hr, hhi, ?_⟩
  have hs := Real.sq_sqrt hxy.le
  have herr (z : V) :
      av (fun ε => |H r z ε - proj (v z) ε|) ≤ Real.sqrt (d x y) / 16 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (av_sq_le _).trans ?_
    simp only [sq_abs]
    exact ((hh r hr).error z).trans (by linarith only [hs, hhi, hxy])
  have pair (a b u w : ℝ) : |u-w| ≤ |a-u| + |a-b| + |b-w| := by
    rw [abs_sub_comm a u]
    linarith only [abs_sub_le u a w, abs_sub_le a b w]
  have hm := av_mono (fun ε => pair (H r x ε) (H r y ε) (proj (v x) ε) (proj (v y) ε))
  rw [av_add, av_add] at hm
  have hp := proj_abs_lower (v x - v y)
  simp only [proj_sub, hv] at hp
  have hsep : Real.sqrt (d x y) / 8 ≤ av (fun ε => |H r x ε - H r y ε|) := by
    linarith only [hp, hm, herr x, herr y]
  have hradius : Real.sqrt (d x y) / 256 ≤ Real.sqrt r := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hs, hlo, hxy]
  calc
    _ = (Real.sqrt (d x y) / 256) * (Real.sqrt (d x y) / 8) := by linarith only [hs]
    _ ≤ _ := mul_le_mul hradius hsep (by positivity) (Real.sqrt_nonneg r)

/-- At least one scale gives separation proportional to the distance. -/
theorem scale_lower (hv : ∀ x y, energy (v x - v y) = d x y)
    (R : Finset ℝ)
    (cover : ∀ x y, 0 < d x y → ∃ r ∈ R, d x y / 32768 < r ∧ r ≤ d x y / 4096)
    (H : ℝ → V → (I → Bool) → ℝ) (hh : ∀ r ∈ R, AtScale d v r (H r))
    (x y : V) (hxy : 0 < d x y) :
    ∃ r ∈ R, d x y / 2048 ≤ Real.sqrt r * av (fun ε => |H r x ε - H r y ε|) := by
  obtain ⟨r, hr, _, hsep⟩ := scale_witness hv R cover H hh x y hxy
  exact ⟨r, hr, hsep⟩

end SC
