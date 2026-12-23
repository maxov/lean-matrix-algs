module
public import Algorithms.Foundations.Approximation.Exponential
public import Algorithms.Foundations.Approximation.Primitive
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Standard normal CDF by polynomial integration and truncation.
The same primitive evaluated at the cutoff supplies the normalizer.
The cutoff grows linearly in the number of requested bits. -/
@[expose] public section
noncomputable section
namespace RAMLib.Approximation.Gaussian
open MeasureTheory ProbabilityTheory Real Finset

def kernel (t : ℝ) := exp (-(1/2)*t^2)
def area (x : ℝ) := ∫ t in (0:ℝ)..x, kernel t
def scale := √(2*π)
def series (m : ℕ) := primitive (fun i => (-(1/2):ℝ)^i / i.factorial) (terms (m^2) (2*m))
def positive (m : ℕ) (x : ℝ) := series m (min x m) / (2*series m m)
def cdf (b : ℕ) (x : ℝ) :=
  if x < 0 then 1/2 - positive (b+3) (-x) else 1/2 + positive (b+3) x

theorem scale_ge : 2 ≤ scale := (le_sqrt (by norm_num) (by positivity)).mpr
  (by linarith [pi_gt_three])

theorem integrable : Integrable kernel := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)

theorem half : (∫ t in Set.Ioi 0, kernel t) = scale / 2 := by
  unfold kernel scale
  rw [integral_gaussian_Ioi,show π/(1/2) = 2*π by ring]

theorem split (x : ℝ) : area x + (∫ t in Set.Ioi x, kernel t) = scale / 2 :=
  (intervalIntegral.integral_interval_add_Ioi integrable.integrableOn integrable.integrableOn).trans half

theorem area_neg (x : ℝ) : area (-x) = -area x := by
  have eq := intervalIntegral.integral_comp_neg (a := 0) (b := x) kernel
  simp only [neg_zero,show (fun t => kernel (-t)) = kernel by funext t; simp [kernel]] at eq
  unfold area
  rw [eq,intervalIntegral.integral_symm (-x)]

theorem distribution (x : ℝ) :
    (gaussianReal 0 1).real (Set.Iio x) = 1/2 + area x / scale := by
  have eq : gaussianPDFReal 0 1 = fun t => scale⁻¹ * kernel t := by
    funext t
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,scale,kernel]
    ring_nf
  have nonneg : 0 ≤ ∫ t in Set.Iio x, gaussianPDFReal 0 1 t := by
    rw [eq]
    exact integral_nonneg fun t => by unfold scale kernel; positivity
  rw [Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal nonneg,
    eq,integral_const_mul,← integral_Iic_eq_integral_Iio]
  have sum : (∫ t in Set.Iic x, kernel t) + (∫ t in Set.Ioi x, kernel t) = scale := by
    rw [intervalIntegral.integral_Iic_add_Ioi integrable.integrableOn integrable.integrableOn]
    unfold kernel scale
    rw [integral_gaussian,show π/(1/2) = 2*π by ring]
  have pos : 0 < scale := by linarith [scale_ge]
  field_simp
  linarith [split x]

variable {m : ℕ} {x : ℝ}

theorem series_error (lo : 0 ≤ x) (hi : x ≤ m) :
    |series m x - area x| ≤ 1/2^m := by
  have cont : Continuous kernel := by unfold kernel; fun_prop
  have bound : (m:ℝ) ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self.le
  apply le_trans (primitive_error cont lo (ε := 1/2^(2*m)) (n := terms (m^2) (2*m))
    (c := fun i => (-(1/2):ℝ)^i / i.factorial) ?_)
  · rw [two_mul,pow_add]
    field_simp
    exact hi.trans bound
  rintro t ⟨ht,tx⟩
  have ht' : 2*|-(1/2)*t^2| ≤ ((m^2:ℕ):ℝ) := by
    rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_of_nonneg (sq_nonneg t)]
    push_cast
    nlinarith
  rw [abs_sub_comm]
  convert exp_error ht' (2*m) using 3 <;> try rfl
  apply sum_congr rfl
  intro i _
  rw [pow_mul,mul_pow]
  ring

theorem tail (hm : 2 ≤ m) (hx : (m:ℝ) ≤ x) : |area x - scale/2| ≤ 1/2^m := by
  have nonneg : 0 ≤ ∫ t in Set.Ioi x, kernel t :=
    integral_nonneg fun t => (exp_pos _).le
  rw [abs_sub_comm,← eq_sub_iff_add_eq'.mpr (split x),abs_of_nonneg nonneg]
  refine (setIntegral_mono_on integrable.integrableOn (integrableOn_exp_neg_Ioi x)
    measurableSet_Ioi ?_).trans ?_
  · intro t ht
    have : (2:ℝ) ≤ t := (show (2:ℝ) ≤ m by exact_mod_cast hm).trans (hx.trans (le_of_lt ht))
    exact exp_le_exp.mpr (by nlinarith)
  rw [integral_exp_neg_Ioi,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_left₀ (by norm_num)
    exp_one_gt_two.le m).trans (by rw [← exp_natCast_mul,mul_one]; exact exp_le_exp.mpr hx))

theorem clipped (hm : 2 ≤ m) (lo : 0 ≤ x) :
    |series m (min x m) - area x| ≤ 3*(1/2^m) := by
  have pos : 0 < (1:ℝ)/2^m := by positivity
  rcases le_total x (m:ℝ) with h|h
  · rw [min_eq_left h]
    exact (series_error lo h).trans (by linarith)
  rw [min_eq_right h,abs_le]
  have a := abs_le.mp (series_error (m := m) (by positivity) le_rfl)
  have b := abs_le.mp (tail hm (x := m) le_rfl)
  have c := abs_le.mp (tail hm h)
  constructor <;> linarith

theorem normalizer (hm : 2 ≤ m) : |2*series m m - scale| ≤ 4*(1/2^m) := by
  have a := abs_le.mp (series_error (m := m) (by positivity) le_rfl)
  have b := abs_le.mp (tail hm (x := m) le_rfl)
  rw [abs_le]
  constructor <;> linarith

theorem positive_error (b : ℕ) (lo : 0 ≤ x) :
    |positive (b+3) x - area x / scale| ≤ 1/2^b := by
  have den := normalizer (m := b+3) (by omega)
  have small : (1:ℝ)/2^(b+3) ≤ 1/8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have large : 1 ≤ 2*series (b+3) (b+3:ℕ) := by linarith [scale_ge,abs_le.mp den]
  have nn : 0 ≤ area x := intervalIntegral.integral_nonneg lo (fun _ _ => (exp_pos _).le)
  have rem : 0 ≤ ∫ t in Set.Ioi x, kernel t := integral_nonneg fun _ => (exp_pos _).le
  have dom : |area x| ≤ scale := by rw [abs_of_nonneg nn]; linarith [split x,scale_ge]
  refine (ratio_error (by linarith [scale_ge]) dom large (clipped (by omega) lo) den).trans ?_
  rw [pow_add]
  field_simp
  norm_num

theorem cdf_error (b : ℕ) (x : ℝ) :
    |cdf b x - (gaussianReal 0 1).real (Set.Iio x)| ≤ 1/2^b := by
  rw [distribution,cdf]
  split
  next h =>
    have e := positive_error b (neg_nonneg.mpr h.le)
    rw [area_neg,neg_div,abs_le] at e
    rw [abs_le]
    constructor <;> linarith
  next h =>
    rw [add_sub_add_left_eq_sub]
    exact positive_error b (le_of_not_gt h)

end RAMLib.Approximation.Gaussian
