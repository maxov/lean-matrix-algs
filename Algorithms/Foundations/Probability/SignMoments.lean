module

public import Algorithms.Foundations.Probability.Cube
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
      Real.exp (a^2/T) * Real.exp (x^2/T) := by
  let D := T + 2*a^2
  have hD : 0 < D := by unfold D; positivity
  change (Real.exp ((x+a)^2 / D) + Real.exp ((x-a)^2 / D)) / 2 ≤ _
  calc
    _ = Real.exp ((x^2+a^2) / D) * Real.cosh (2*x*a / D) := by
      rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
      congr 3 <;> ring
    _ ≤ Real.exp ((x^2+a^2) / D) * Real.exp ((2*x*a / D)^2 / 2) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      unfold D
      linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ a^4 by positivity),
        mul_nonneg hT.le (show 0 ≤ a^4 by positivity), show 0 ≤ a^6 by positivity]

/-- Each new sign costs twice its squared coefficient in the denominator. -/
private theorem partial_exp (v : I → ℝ) (b : ℝ) (hb : 0 < b) (s : Finset I) :
    av (fun ε : I → Bool => Real.exp ((∑ j ∈ s, sg (ε j) * v j)^2 /
      (b + 2 * ∑ j ∈ s, (v j)^2))) ≤ Real.exp ((∑ j ∈ s, (v j)^2) / b) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let E := ∑ j ∈ s, (v j)^2
    have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
    have hT : 0 < b + 2*E := by positivity
    have hcost : Real.exp ((v i)^2 / (b+2*E)) ≤ Real.exp ((v i)^2 / b) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) hb (by linarith))
    rw [sum_insert hi (f := fun j => (v j)^2),
      show b + 2*((v i)^2 + E) = b+2*E + 2*(v i)^2 by ring,
      av_insert v hi (fun x => Real.exp (x^2 / (b+2*E + 2*(v i)^2)))]
    refine (av_mono (fun ε : I → Bool =>
      exp_pair (∑ j ∈ s, sg (ε j) * v j) (v i) (b+2*E) hT)).trans ?_
    rw [av_mul, add_div, Real.exp_add]
    exact mul_le_mul hcost ih (av_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le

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
    _ ≤ Real.exp (energy v / (28*r)) := partial_exp v _ hb univ
    _ ≤ Real.exp (1/2) := Real.exp_le_exp.mpr ((div_le_iff₀ hb).mpr (by linarith))
    _ ≤ 1 / (1 - 1/2) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = 2 := by norm_num

end SC
