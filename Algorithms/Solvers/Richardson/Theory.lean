import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/-! The mathematical iterate and contraction estimate shared by both implementations. -/
namespace MatrixAlgorithms
noncomputable section

def richardson {n : ℕ} (A B : Vec n → Vec n) (b x : Vec n) (η : ℝ) (k : ℕ) :=
  (fun v => v + η • B (b - A v))^[k] x

namespace Richardson
variable {n : ℕ}

def l2 (x : Vec n) := Real.sqrt (dotProduct x x)

def Contract (A B : Vec n →ₗ[ℝ] Vec n) (η ρ : ℝ) :=
  0 ≤ ρ ∧ ρ < 1 ∧ ∀ v, l2 (v - η • B (A v)) ≤ ρ * l2 v

theorem convergence (A B : Vec n →ₗ[ℝ] Vec n) (b x z : Vec n) (η ρ : ℝ)
    (sol : A z = b) (h : Contract A B η ρ) (k : ℕ) :
    l2 (richardson A B b x η k - z) ≤ ρ^k * l2 (x-z) := by
  subst b
  unfold richardson
  induction k with
  | zero => simp
  | succ i ih =>
    have step (u : Vec n) : u + η • B (A z - A u) - z = u - z - η • B (A (u-z)) := by
      rw [map_sub A,← neg_sub (A u) (A z),map_neg,smul_neg]
      abel
    rw [Function.iterate_succ_apply',step,pow_succ',mul_assoc]
    exact (h.2.2 _).trans (mul_le_mul_of_nonneg_left ih h.1)

open Matrix in
theorem diagonalHalf (d : Vec n) (pos : ∀ i, 0 < d i) :
    Contract (Matrix.diagonal d).mulVecLin
      (Matrix.diagonal (fun i => 1 / d i)).mulVecLin
      (1/2) (1/2) := by
  refine ⟨by norm_num,by norm_num,fun v => ?_⟩
  have cancel : (Matrix.diagonal (fun i => 1 / d i)).mulVecLin
      ((Matrix.diagonal d).mulVecLin v) = v := by
    ext i
    change (Matrix.diagonal (fun i => 1 / d i) *ᵥ (Matrix.diagonal d *ᵥ v)) i = _
    rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,← mul_assoc,div_mul_cancel₀ _ (pos i).ne',one_mul]
  rw [cancel,show v - (1/2 : ℝ) • v = (1/2 : ℝ) • v by ext; simp; ring]
  unfold l2
  rw [show dotProduct ((1/2 : ℝ) • v) ((1/2 : ℝ) • v) = (1/2 : ℝ)^2 * dotProduct v v by
        simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]

end Richardson
end
end MatrixAlgorithms
