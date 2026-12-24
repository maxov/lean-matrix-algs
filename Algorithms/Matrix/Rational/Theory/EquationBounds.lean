import Algorithms.Matrix.Rational.Theory.RealEquations
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Distortion of distances under affine equation elimination

Coordinate projection never increases Euclidean length. For reconstruction,
bound the operator norm by the Frobenius norm and use its rational upper
bound (1 + ‖N‖²) / 2. This gives a computable change of radius without
square roots or lower bounds on singular values.
-/
namespace MatrixAlgorithms.Rational.Equations
open Matrix Finset

variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

theorem project_sq_le (x : Fin d → ℝ) : project A x ⬝ᵥ project A x ≤ x ⬝ᵥ x := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => x i * x i)
    (subset_univ (univ.image (column A))) (fun i _ _ => mul_self_nonneg _)
  rw [sum_image (column_injective A).injOn] at h
  exact h

def stretch : ℚ := (1 + ∑ i, N A i ⬝ᵥ N A i) / 2

theorem stretch_pos : 0 < stretch A :=
  div_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)) zero_lt_two

private theorem frobenius (M : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ((1 + ∑ i, M i ⬝ᵥ M i) / 2)^2 * (x ⬝ᵥ x) := by
  calc
    _ ≤ (∑ i, M i ⬝ᵥ M i) * (x ⬝ᵥ x) := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      simpa only [sq,dotProduct,mulVec] using sum_mul_sq_le_sq_mul_sq univ (M i) x
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => mul_self_nonneg (x i))
      nlinarith only [sq_nonneg ((∑ i, M i ⬝ᵥ M i) - 1)]

theorem liftReal_dist (x y : Fin (k A) → ℝ) :
    (liftReal A b x - liftReal A b y) ⬝ᵥ (liftReal A b x - liftReal A b y) ≤
      (stretch A : ℝ)^2 * ((x-y) ⬝ᵥ (x-y)) := by
  rw [liftReal,liftReal,add_sub_add_left_eq_sub,← mulVec_sub]
  simpa [stretch,dotProduct] using frobenius ((N A).map (Rat.castHom ℝ)) (x - y)

theorem liftReal_ball (x y : Fin (k A) → ℝ) {ρ : ℝ}
    (h : (x-y) ⬝ᵥ (x-y) ≤ (ρ / (stretch A : ℝ))^2) :
    (liftReal A b x - liftReal A b y) ⬝ᵥ (liftReal A b x - liftReal A b y) ≤ ρ^2 := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr (stretch_pos A)
  refine (liftReal_dist A b x y).trans ?_
  rw [div_pow] at h
  exact (le_div_iff₀' (pow_pos hp _)).mp h

end MatrixAlgorithms.Rational.Equations
