module
public import Algorithms.Foundations.Approximation.Primitive
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Approximate arctangents using only arithmetic and comparisons.
Reduction to the interval [0,1/2] gives geometric decay. The same
series supplies the normalizer, so the algorithm has no π literal. -/
@[expose] public section
noncomputable section
namespace RAMLib.Approximation.Arctan
open Real Finset

def series := primitive (fun i => (-1:ℝ)^i)
def quarter (n : ℕ) := 2*series n (1/2) - series n (1/7)
def small (n : ℕ) (x : ℝ) :=
  if x ≤ 1/2 then series n x else quarter n - series n ((1-x)/(1+x))
def unit (n : ℕ) (x : ℝ) := small n x / (4*quarter n)
def positive (n : ℕ) (x : ℝ) := if x ≤ 1 then unit n x else 1/2 - unit n x⁻¹
def normalized (b : ℕ) (x : ℝ) :=
  if x < 0 then -positive (b+4) (-x) else positive (b+4) x

variable {x : ℝ} (n : ℕ)

theorem series_error (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    |series n x - arctan x| ≤ 1/2^n := by
  have cont : Continuous (fun t : ℝ => (1+t^2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by change 1+t^2 ≠ 0; positivity)
  have eq : arctan x = ∫ t in (0:ℝ)..x, (1+t^2)⁻¹ := by
    rw [integral_inv_one_add_sq,arctan_zero,sub_zero]
  rw [eq]
  refine (primitive_error cont lo (c := fun i => (-1:ℝ)^i) (n := n)
    (ε := 1/2^n) ?_).trans (mul_le_of_le_one_right (by positivity) (by linarith))
  rintro t ⟨ht,hx⟩
  have p : 0 < 1+t^2 := by positivity
  simp only [pow_mul,← mul_pow,neg_one_mul]
  have rem : (∑ i ∈ range n, (-t^2)^i) - (1+t^2)⁻¹ = -((-t^2)^n)/(1+t^2) := by
    rw [eq_div_iff p.ne',sub_mul,inv_mul_cancel₀ p.ne']
    linarith only [geom_sum_mul (-t^2) n]
  rw [rem,abs_div,abs_neg,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg t),abs_of_pos p]
  apply (div_le_self (by positivity) (by nlinarith : 1 ≤ 1+t^2)).trans
  rw [← one_pow n (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (sq_nonneg t) (by nlinarith) _

theorem quarter_error : |quarter n - π/4| ≤ 3*(1/2^n) := by
  have a := abs_le.mp (series_error n (x := 1/2) (by norm_num) le_rfl)
  have b := abs_le.mp (series_error n (x := 1/7) (by norm_num) (by norm_num))
  rw [quarter,← two_mul_arctan_inv_2_sub_arctan_inv_7,← one_div,← one_div]
  rw [abs_le]
  constructor <;> linarith

theorem small_error (lo : 0 ≤ x) (hi : x ≤ 1) :
    |small n x - arctan x| ≤ 4*(1/2^n) := by
  unfold small
  split
  next h => exact (series_error n lo h).trans (by linarith [show 0 < (1:ℝ)/2^n by positivity])
  next h =>
    let y := (1-x)/(1+x)
    have p : 0 < 1+x := by positivity
    have a : 0 ≤ y := div_nonneg (by linarith) p.le
    have b : y ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith)
    have t : x*y < 1 := by nlinarith
    have id : arctan x + arctan y = π/4 := by
      rw [arctan_add t,← arctan_one]
      congr 1
      rw [div_eq_iff (by linarith : 1-x*y ≠ 0)]
      unfold y
      field_simp
      ring
    change |quarter n - series n y - arctan x| ≤ _
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (quarter_error n),abs_le.mp (series_error n a b)]

theorem unit_error (lo : 0 ≤ x) (hi : x ≤ 1) :
    |unit (n+4) x - arctan x / π| ≤ 1/2^n := by
  have radius : 1/(2:ℝ)^(n+4) = (1/2^n)/16 := by rw [pow_add]; ring
  have bound := abs_le.mp (quarter_error (n+4))
  rw [radius] at bound
  have z : (1:ℝ)/2^n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have den : |4*quarter (n+4) - π| ≤ 12*(1/2^(n+4)) := by
    rw [abs_le,radius]
    constructor <;> linarith
  have large : 1 ≤ 4*quarter (n+4) := by linarith [pi_gt_three]
  have dom : |arctan x| ≤ π := by
    rw [abs_of_nonneg (arctan_nonneg.mpr lo)]
    linarith [arctan_lt_pi_div_two x,pi_pos]
  exact (ratio_error pi_pos dom large (small_error _ lo hi) den).trans_eq (by rw [radius]; ring)

theorem positive_error (lo : 0 ≤ x) :
    |positive (n+4) x - arctan x / π| ≤ 1/2^n := by
  unfold positive
  split
  next h => exact unit_error n lo h
  next h =>
    have inv := unit_error n (inv_nonneg.mpr lo) (inv_le_one_of_one_le₀ (le_of_not_ge h))
    rw [arctan_inv_of_pos (by linarith : 0 < x),sub_div,div_right_comm,
      div_self pi_ne_zero] at inv
    rw [abs_le] at inv ⊢
    constructor <;> linarith

theorem normalized_error (x : ℝ) :
    |normalized n x - arctan x / π| ≤ 1/2^n := by
  unfold normalized
  split
  next h =>
    have inv := positive_error n (neg_nonneg.mpr h.le)
    rw [arctan_neg,neg_div,← abs_neg,neg_sub] at inv
    simpa only [sub_eq_add_neg,add_comm] using inv
  next h => exact positive_error n (le_of_not_gt h)

end RAMLib.Approximation.Arctan
