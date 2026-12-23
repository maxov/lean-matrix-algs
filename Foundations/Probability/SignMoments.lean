module

public import Foundations.Probability.Cube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Moments of a random sign projection

Pairing sign vectors that differ in one coordinate gives the recursions for
the second and fourth moments and for the exponential moment of the square.
All averages are finite, including when the index type is empty.
-/

@[expose] public section
noncomputable section
namespace SC
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem proj_bound (x : I → ℝ) (ε : I → Bool) :
    (proj x ε)^2 ≤ (Fintype.card I : ℝ) * energy x := by
  have eq (i) : (sg (ε i))^2 = 1 := by cases h : ε i <;> norm_num [sg]
  simpa only [proj,energy,eq,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => sg (ε i)) x

omit [DecidableEq I] in
theorem proj_diff (x y : I → ℝ) (ε : I → Bool) :
    proj x ε - proj y ε = proj (x-y) ε := by
  simp [proj,mul_sub,sum_sub_distrib]

private theorem flip_av (i : I) (f : (I → Bool) → ℝ) :
    av (fun ε => (f ε + f (toggle {i} ε)) / 2) = av f := by
  unfold av RAMLib.Random.mean
  rw [← Finset.sum_div, sum_add_distrib, sum_toggle]
  ring

/-- Pairing opposite signs removes one coordinate from an average. -/
theorem av_insert (v : I → ℝ) {i : I} {s : Finset I} (hi : i ∉ s) (f : ℝ → ℝ) :
    av (fun ε : I → Bool => f (∑ j ∈ insert i s, sg (ε j) * v j)) =
    av (fun ε : I → Bool => (f ((∑ j ∈ s, sg (ε j) * v j) + v i) +
        f ((∑ j ∈ s, sg (ε j) * v j) - v i)) / 2) := by
  rw [← flip_av i]
  congr 1
  funext ε
  have ht : ∑ j ∈ s, sg (toggle {i} ε j) * v j = ∑ j ∈ s, sg (ε j) * v j := by
    refine sum_congr rfl fun j hj => ?_
    simp [toggle, show j ≠ i by rintro rfl; contradiction]
  rw [sum_insert hi, sum_insert hi, ht]
  cases h : ε i <;> simp [toggle, h, sg, sub_eq_add_neg, add_comm]

private theorem partial_sq (v : I → ℝ) (s : Finset I) :
    av (fun ε : I → Bool => (∑ j ∈ s, sg (ε j) * v j)^2) = ∑ j ∈ s, (v j)^2 := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, av_const, zero_pow (by decide : 2 ≠ 0)]
  | @insert i s hi ih =>
    rw [av_insert v hi (fun x => x^2), sum_insert hi]
    have pair (x a : ℝ) : ((x+a)^2 + (x-a)^2) / 2 = a^2 + x^2 := by ring
    simp only [pair, av_add, av_const, ih]

/-- The second moment is exactly the squared Euclidean norm. -/
theorem proj_sq (v : I → ℝ) : av (fun ε => (proj v ε)^2) = energy v :=
  partial_sq v univ

private theorem partial_fourth (v : I → ℝ) (s : Finset I) :
    av (fun ε : I → Bool => (∑ j ∈ s, sg (ε j) * v j)^4) ≤
      3 * (∑ j ∈ s, (v j)^2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [av_insert v hi (fun x => x^4), sum_insert hi]
    have pair (x a : ℝ) : ((x+a)^4 + (x-a)^4) / 2 = a^4 + 6*a^2*x^2 + x^4 := by ring
    simp only [pair, av_add, av_const, av_mul, partial_sq]
    linarith [sq_nonneg ((v i)^2)]

private theorem abs_poly (x t : ℝ) (ht : 0 ≤ t) :
    12*t^2*x^2 ≤ 16*t^3*|x| + x^4 := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - 2*t)))
    (show 0 ≤ |x| + 4*t by positivity)
  rw [show x^4 = (|x|^2)^2 by rw [sq_abs]; ring, ← sq_abs x]
  linarith

/-- A fourth-moment argument bounds the mean absolute projection from below. -/
theorem proj_abs_lower (v : I → ℝ) :
    Real.sqrt (energy v) / 4 ≤ av (fun ε => |proj v ε|) := by
  have he : 0 ≤ energy v := sum_nonneg fun i _ => sq_nonneg _
  rcases he.eq_or_lt with hz | hp
  · rw [← hz, Real.sqrt_zero, zero_div]
    exact av_nonneg fun _ => abs_nonneg _
  let t := Real.sqrt (energy v)
  have ht : 0 < t := Real.sqrt_pos_of_pos hp
  have ht2 : t^2 = energy v := Real.sq_sqrt he
  have h4 : av (fun ε => (proj v ε)^4) ≤ 3 * (energy v)^2 :=
    partial_fourth v univ
  have h := av_mono (fun ε => abs_poly (proj v ε) t ht.le)
  rw [av_mul, av_add, av_mul, proj_sq] at h
  rw [← ht2] at h h4
  change t / 4 ≤ _
  apply (mul_le_mul_iff_right₀ (show 0 < t^3 by positivity)).mp
  linarith [pow_nonneg ht.le 4]

private theorem exp_pair (x a T : ℝ) (hT : 0 < T) :
    (Real.exp ((x+a)^2 / (T + 2*a^2)) + Real.exp ((x-a)^2 / (T + 2*a^2))) / 2 ≤
      Real.sqrt ((T + 2*a^2)/T) * Real.exp (x^2/T) := by
  let D := T + 2*a^2
  have hD : 0 < D := by unfold D; positivity
  change (Real.exp ((x+a)^2 / D) + Real.exp ((x-a)^2 / D)) / 2 ≤ _
  calc
    _ = Real.exp ((x^2+a^2) / D) * Real.cosh (2*x*a / D) := by
      rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 3 <;> ring
    _ ≤ Real.exp ((x^2+a^2) / D) * Real.exp ((2*x*a / D)^2 / 2) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
    _ ≤ Real.exp (a^2 / D) * Real.exp (x^2 / T) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      unfold D
      linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ a^4 by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply Real.le_sqrt_of_sq_le
      rw [sq, ← Real.exp_add, ← add_div]
      refine (Real.exp_bound_div_one_sub_of_interval (by positivity)
        ((div_lt_one hD).mpr (by unfold D; linarith))).trans ?_
      rw [show 1 - (a^2 + a^2) / D = T / D by field_simp; unfold D; ring]
      rw [one_div, inv_div]

/-- The square-root factors telescope as the squared coefficients accumulate. -/
private theorem partial_exp (v : I → ℝ) (b : ℝ) (hb : 0 < b) (s : Finset I) :
    av (fun ε : I → Bool => Real.exp ((∑ j ∈ s, sg (ε j) * v j)^2 /
      (b + 2 * ∑ j ∈ s, (v j)^2))) ≤ Real.sqrt ((b + 2 * ∑ j ∈ s, (v j)^2) / b) := by
  induction s using Finset.induction_on with
  | empty => simp [hb.ne']
  | @insert i s hi ih =>
    let E := ∑ j ∈ s, (v j)^2
    have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
    have hT : 0 < b + 2*E := by positivity
    rw [sum_insert hi (f := fun j => (v j)^2),
      show b + 2*((v i)^2 + E) = b+2*E + 2*(v i)^2 by ring,
      av_insert v hi (fun x => Real.exp (x^2 / (b+2*E + 2*(v i)^2)))]
    refine (av_mono (fun ε : I → Bool =>
      exp_pair (∑ j ∈ s, sg (ε j) * v j) (v i) (b+2*E) hT)).trans ?_
    rw [av_mul]
    refine (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hT.ne']

/-- Gaussian upper bound for the exponential moment of a squared sign
projection. The positive slack `b` avoids any division by zero. -/
theorem proj_exp_sq (v : I → ℝ) {b : ℝ} (hb : 0 < b) :
    av (fun ε => Real.exp ((proj v ε)^2 / (b + 2 * energy v))) ≤
      Real.sqrt ((b + 2 * energy v) / b) :=
  partial_exp v b hb univ

/-- Lower tails require just two moments of the squared projection. -/
theorem proj_exp_neg_sq (v : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    av (fun ε => Real.exp (-(t * (proj v ε)^2))) ≤
      Real.exp (-(t * energy v) + 3 * (t * energy v)^2 / 2) := by
  have neg (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x^2 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hp : 0 ≤ 1 - x + x^2 / 2 := by nlinarith [sq_nonneg (x-1)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hx) hp,
      show 0 ≤ x^4 by positivity]
  have h4 : av (fun ε => (proj v ε)^4) ≤ 3 * (energy v)^2 := partial_fourth v univ
  calc
    _ ≤ av (fun ε => 1 - t * (proj v ε)^2 + t^2 / 2 * (proj v ε)^4) :=
      av_mono fun ε => (neg _ (by positivity)).trans_eq (by ring)
    _ ≤ -(t * energy v) + 3 * (t * energy v)^2 / 2 + 1 := by
      rw [av_add, av_sub, av_const, av_mul, proj_sq, av_mul]
      linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg t)]
    _ ≤ _ := Real.add_one_le_exp _

/-- A uniform exponential moment bound for vectors of energy at most `14*r`. -/
theorem proj_exp (v : I → ℝ) (r : ℝ) (hr : 0 < r) (hv : energy v ≤ 14*r) :
    av (fun ε => Real.exp ((proj v ε)^2 / (56*r))) ≤ 2 := by
  have hb : 0 < 28*r := by positivity
  have hD : 0 < 28*r + 2*energy v :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ av (fun ε => Real.exp ((proj v ε)^2 / (28*r + 2*energy v))) := by
      exact av_mono fun ε => Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_left (sq_nonneg _) hD (by linarith))
    _ ≤ Real.sqrt ((28*r + 2*energy v) / (28*r)) := proj_exp_sq v hb
    _ ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hb).mpr (by linarith)⟩

end SC
