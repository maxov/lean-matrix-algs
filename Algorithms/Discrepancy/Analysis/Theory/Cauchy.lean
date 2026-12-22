import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Taylor remainders for the finite-step argument

The hypotheses here concern one scalar holomorphic function. In the audit
this function is the potential of a single fixed branch along one trial
path. Proving those hypotheses for the barrier is a separate step.

We prove the bound for every truncation order, with a bound on the boundary
circle alone. The estimates for freezing and moving use orders 1 and 3.
The final lemmas use ordinary real derivatives of the real restriction.
-/

namespace MatrixDiscrepancy

open Metric Filter Topology
open scoped NNReal

variable {f : ℂ → ℂ} {B R : ℝ}

/-- A Cauchy estimate for the n-th summand at an arbitrary displacement z.
The coefficient estimate is the special case z = 1. -/
theorem cauchy_term_bound (hR : 0 < R) (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖f w‖ ≤ 2 * B)
    (n : ℕ) (z : ℂ) :
    ‖cauchyPowerSeries f 0 R n (fun _ => z)‖ ≤ 2 * B * (‖z‖ / R)^n := by
  have hi : ∀ w ∈ sphere (0 : ℂ) R,
      ‖(z / (w - 0)) ^ n • (w - 0)⁻¹ • f w‖ ≤
        (‖z‖ / R)^n * (R⁻¹ * (2 * B)) := by
    intro w hw
    have hw' : ‖w - 0‖ = R := by simpa [mem_sphere,dist_eq_norm] using hw
    rw [norm_smul, norm_smul, norm_pow, norm_div, norm_inv, hw']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb w hw)
      (inv_nonneg.mpr hR.le)) (pow_nonneg (div_nonneg (norm_nonneg _) hR.le) _)
  rw [cauchyPowerSeries_apply]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hi).trans_eq ?_
  rw [mul_left_comm R, mul_inv_cancel_left₀ hR.ne', mul_comm]

/-- At a point inside the disk, the Cauchy summands are the actual Taylor
terms. This equality of individual terms also applies outside the disk. -/
theorem cauchy_term_eq_deriv (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (n : ℕ) (z : ℂ) :
    cauchyPowerSeries f 0 R n (fun _ => z) =
      z ^ n * iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  lift R to ℝ≥0 using hR.le
  have hc := (hf.hasFPowerSeriesOnBall hR).factorial_smul z n
  rw [nsmul_eq_mul, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hc
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm]
  exact hc

/-- The error after keeping terms 0 through k-1 is at most twice the
geometric majorant for term k, provided the radius ratio is at most 1/2. -/
theorem cauchy_remainder (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖f w‖ ≤ 2 * B)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R / 2) :
    ‖f z - ∑ n ∈ Finset.range k, z ^ n * iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤
      4 * B * (‖z‖ / R)^k := by
  let q := ‖z‖ / R
  have hq : 0 ≤ q := div_nonneg (norm_nonneg _) hR.le
  have hq' : q ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith only [hz])
  have hB : 0 ≤ B := by
    have hs : (R : ℂ) ∈ sphere (0 : ℂ) R := by
      rw [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.le]
    linarith only [(norm_nonneg _).trans (hb _ hs)]
  have hs : HasSum (fun n => cauchyPowerSeries f 0 R n (fun _ => z)) (f z) := by
    lift R to ℝ≥0 using hR.le
    have hmem : z ∈ Metric.eball 0 R := by
      rw [Metric.eball_coe, mem_ball_zero_iff]
      linarith
    simpa only [zero_add] using (hf.hasFPowerSeriesOnBall hR).hasSum hmem
  simp_rw [← cauchy_term_eq_deriv hR hf]
  have ht := (hasSum_nat_add_iff' k).mpr hs
  have hg := (hasSum_geometric_of_lt_one hq (show q < 1 by linarith)).mul_left
    (2 * B * q^k)
  have hle : ∀ n : ℕ, ‖cauchyPowerSeries f 0 R (n+k) (fun _ => z)‖ ≤
      2 * B * q^k * q^n := by
    intro n
    refine (cauchy_term_bound hR hb (n+k) z).trans_eq ?_
    rw [Nat.add_comm n k, pow_add, ← mul_assoc]
  refine (ht.norm_le_of_bounded hg hle).trans ?_
  have hi : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - q)]
    linarith
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * B * q^k)).trans_eq ?_
  change _ = 4 * B * q^k
  ring

/-- Cauchy's bound for the real part along the real line. -/
theorem cauchy_remainder_re (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖f w‖ ≤ 2 * B)
    (k : ℕ) {η : ℝ} (hη : 0 ≤ η) (hs : η ≤ R / 2) :
    |(f η).re - ∑ n ∈ Finset.range k,
      η ^ n * (iteratedDeriv n f 0).re / (n.factorial : ℝ)| ≤
      4 * B * (η / R)^k := by
  have hnorm : ‖(η : ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_of_nonneg hη]
  have h := cauchy_remainder hR hf hb k η (hnorm.trans_le hs)
  have hi := (Complex.abs_re_le_norm _).trans h
  simpa only [hnorm, Complex.sub_re, Complex.re_sum, Complex.div_natCast_re,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hi

/-- The first-order tail controls the auxiliary freeze path. -/
theorem cauchy_freeze (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖f w‖ ≤ 2 * B)
    {η : ℝ} (hη : 0 ≤ η) (hs : η ≤ R / 2) :
    |(f η).re - (f 0).re| ≤ 4 * B * (η / R) := by
  simpa using cauchy_remainder_re hR hf hb 1 hη hs

/-- The scalar function to which the real-variable curvature estimates apply. -/
noncomputable def realPath (f : ℂ → ℂ) (t : ℝ) : ℝ := (f t).re

/-- Holomorphy supplies the first two derivatives on the real axis. -/
theorem realPath_derivs (ha : AnalyticAt ℂ f 0) :
    HasDerivAt (realPath f) (deriv f 0).re 0 ∧
    HasDerivAt (deriv (realPath f)) (deriv (deriv f) 0).re 0 := by
  have hc : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt
      (x := (0 : ℝ)) |>.tendsto
  have hd : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), HasDerivAt (realPath f) (deriv f (t : ℂ)).re t := by
    filter_upwards [hc.eventually ha.eventually_analyticAt] with t ht
    exact ht.differentiableAt.hasDerivAt.real_of_complex
  have hh : HasDerivAt (fun t : ℝ => (deriv f t).re) (deriv (deriv f) 0).re 0 := by
    have hz : AnalyticAt ℂ (deriv f) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact ha.deriv
    simpa only [Complex.ofReal_zero] using hz.differentiableAt.hasDerivAt.real_of_complex
  exact ⟨by simpa only [Complex.ofReal_zero] using hd.self_of_nhds,
    hh.congr_of_eventuallyEq (hd.mono fun _ h => h.deriv)⟩

/-- The cubic error bound uses real derivatives, including the factor 1/2
on the quadratic term. -/
theorem cauchy_trial (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ w ∈ sphere (0 : ℂ) R, ‖f w‖ ≤ 2 * B)
    {η : ℝ} (hη : 0 ≤ η) (hs : η ≤ R / 2) :
    |realPath f η - (realPath f 0 + η * deriv (realPath f) 0 +
      η^2 * deriv (deriv (realPath f)) 0 / 2)| ≤ 4 * B * (η / R)^3 := by
  obtain ⟨h1, h2⟩ := realPath_derivs (hf.analyticAt (closedBall_mem_nhds 0 hR))
  rw [h1.deriv, h2.deriv]
  have h := cauchy_remainder_re hR hf hb 3 hη hs
  have hiter : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  norm_num [realPath, Finset.sum_range_succ, hiter, Nat.factorial] at h ⊢
  exact h


/-- A scalar model on the audit's disk of radius B⁻⁹. This predicate is
required for each of the two orientations separately. -/
structure DiskModel (B : ℝ) (f : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ f (closedBall 0 (1 / B^9))
  bound : ∀ w ∈ sphere (0 : ℂ) (1 / B^9), ‖f w‖ ≤ 2 * B

/-- The upper bound used in the freeze branch of the search. The candidate
may improve on the auxiliary comparison path, and loses the removed term. -/
theorem freeze_estimate {η start stop : ℝ} (hB : 0 < B)
    (hη : 0 ≤ η) (hs : η ≤ 1 / (2 * B^9)) (hf : DiskModel B f)
    (hstart : realPath f 0 = start) (hstop : stop ≤ realPath f η - 8) :
    stop ≤ start + 4 * B^10 * η - 8 := by
  have hs' : η ≤ 1 / B^9 / 2 := by convert hs using 1; ring
  have h := (le_abs_self _).trans (cauchy_freeze (by positivity : 0 < 1 / B^9)
    hf.holo hf.bound hη hs')
  rw [show 4 * B * (η / (1 / B^9)) = 4 * B^10 * η by rw [one_div, div_inv_eq_mul]; ring] at h
  unfold realPath at hstart hstop
  rw [Complex.ofReal_zero] at hstart
  linarith only [h, hstart, hstop]

/-- Each orientation can have a different analytic continuation after
rounding. Cancellation requires only opposite first derivatives, a common
starting value and upper bounds on the two second derivatives. The final
potentials may be smaller than either model prediction. -/
theorem paired_estimate {η start plus minus : ℝ} {g : ℂ → ℂ} (hB : 0 < B)
    (hη : 0 ≤ η) (hs : η ≤ 1 / (2 * B^9)) (hf : DiskModel B f) (hg : DiskModel B g)
    (hf0 : realPath f 0 = start) (hg0 : realPath g 0 = start)
    (hop : deriv (realPath f) 0 = -deriv (realPath g) 0)
    (hf2 : deriv (deriv (realPath f)) 0 ≤ -1 / (48 * B))
    (hg2 : deriv (deriv (realPath g)) 0 ≤ -1 / (48 * B))
    (hplus : plus ≤ realPath f η) (hminus : minus ≤ realPath g η) :
    η^2 / (96 * B) - 4 * B^28 * η^3 ≤ start - (plus + minus) / 2 := by
  have hs' : η ≤ 1 / B^9 / 2 := by convert hs using 1; ring
  have one_side {a : ℂ → ℂ} (ha : DiskModel B a) (ha0 : realPath a 0 = start)
      (ha2 : deriv (deriv (realPath a)) 0 ≤ -1 / (48 * B)) :
      realPath a η ≤ start + η * deriv (realPath a) 0 - η^2 / (96 * B) +
        4 * B^28 * η^3 := by
    have h := (le_abs_self _).trans (cauchy_trial (by positivity : 0 < 1 / B^9)
      ha.holo ha.bound hη hs')
    rw [ha0, show 4 * B * (η / (1 / B^9))^3 = 4 * B^28 * η^3 by
      rw [one_div, div_inv_eq_mul]; ring] at h
    have hc : η^2 * deriv (deriv (realPath a)) 0 / 2 ≤ -(η^2 / (96 * B)) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2
        (sq_nonneg η)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
      field_simp
      ring
    linarith only [h, hc]
  have h1 := hplus.trans (one_side hf hf0 hf2)
  have h2 := hminus.trans (one_side hg hg0 hg2)
  rw [hop] at h1
  linarith only [h1, h2]

end MatrixDiscrepancy
