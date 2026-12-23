import Algorithms.Solvers.Chebyshev.Theory.Convergence
import Algorithms.Solvers.Chebyshev.Theory.Rational
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Accelerated preconditioned linear solves

For a relative energy-norm tolerance ε > 0, it suffices to use
⌈√(M/m) log(2/ε) / 2⌉ queries to each of A and B. For a prescribed
iteration count, `solve` uses no square root or logarithm.
-/
namespace MatrixAlgorithms.Chebyshev

/-- Count operator queries separately, including when k = 0. -/
theorem solveWith_queries {K V : Type*} [Field K] [Add V] [Sub V] [SMul K V]
    (A B : V → V) (b x : V) (m M : K) (k : ℕ) :
    solveWith (fun y u => (A y, u + (1, 0))) (fun y u => (B y, u + (0, 1))) b x m M k
      (0 : ℕ × ℕ) = (solve A B b x m M k, (k, k)) := by
  rw [solveWith_cost b x m M A B (fun _ => (1, 0)) (fun _ => (0, 1))]
  simp [Prod.mk_add_mk, Prod.smul_mk]

noncomputable section
open Real
variable {m M ε : ℝ}

/-- Exponential decay with the factor 2 in the exponent. -/
theorem ratio_le_exp (hm : 0 < m) (hM : m ≤ M) :
    ratio m M ≤ exp (-2 / √(M / m)) := by
  let p := √(M / m)
  change (p - 1) / (p + 1) ≤ exp (-2 / p)
  have hp₁ : 1 ≤ p := sqrt_condition hm hM
  rcases hp₁.eq_or_lt with e | e
  · rw [← e, sub_self, zero_div]
    exact (exp_pos _).le
  have hp : 0 < p := by linarith
  have h := sum_range_le_log_div (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ e) 1
  have q : (1 + p⁻¹) / (1 - p⁻¹) = ((p - 1) / (p + 1))⁻¹ := by
    rw [inv_div]
    field_simp
  rw [q, log_inv] at h
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero,
    mul_zero, div_one] at h
  rw [← log_le_iff_le_exp (div_pos (sub_pos.mpr e) (by positivity)), div_eq_mul_inv (-2 : ℝ) p]
  linarith

/-- Sufficient iteration count for a relative A-seminorm error at most ε. -/
def steps (m M ε : ℝ) := ⌈√(M / m) * log (2 / ε) / 2⌉₊

theorem ratio_pow_le (hm : 0 < m) (hM : m ≤ M) (hε : 0 < ε)
    {k : ℕ} (hk : steps m M ε ≤ k) : 2 * ratio m M ^ k ≤ ε := by
  have hp : 0 < √(M / m) := lt_of_lt_of_le zero_lt_one (sqrt_condition hm hM)
  have hk' := Nat.ceil_le.mp hk
  have rate : (k : ℝ) * (-2 / √(M / m)) ≤ -log (2 / ε) := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith only [hk']
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ratio_nonneg hm hM) (ratio_le_exp hm hM) k) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [← exp_natCast_mul]
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr rate) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [exp_neg, exp_log (by positivity), inv_div]
  exact le_of_eq (by ring)

namespace Spectrum
variable {n : ℕ} {A B : Vec n →ₗ[ℝ] Vec n} (h : Spectrum A B m M)
  {b z : Vec n} (x : Vec n) (sol : A z = b)
include h sol

/-- The classical energy-norm estimate for any number of queries. -/
theorem geometric (k : ℕ) :
    √(energy A (solve A B b x m M k - z)) ≤
      2 * ratio m M ^ k * √(energy A (x - z)) := by
  have hn := ratio_nonneg h.positive h.ordered
  have hw : 0 ≤ 2 * ratio m M ^ k := by positivity
  apply (sqrt_le_sqrt (h.convergence x sol k)).trans
  rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (div_le_self hw (by linarith [sq_nonneg (ratio m M ^ k)])) (sqrt_nonneg _)

/-- All counts at least `steps m M ε` work. -/
theorem accuracy (hε : 0 < ε) {k : ℕ} (hk : steps m M ε ≤ k) :
    √(energy A (solve A B b x m M k - z)) ≤ ε * √(energy A (x - z)) :=
  (h.geometric x sol k).trans
    (mul_le_mul_of_nonneg_right (ratio_pow_le h.positive h.ordered hε hk) (sqrt_nonneg _))

end Spectrum

open Rational RationalVector in
/-- The same error theorem for the executable rational array implementation. -/
theorem Rational.accuracy {n : ℕ} {A B : Vec n →ₗ[ℝ] Vec n}
    {f g : Vector ℚ n → Vector ℚ n} {b : Vector ℚ n} {z : Vec n} {m M : ℚ}
    (h : Spectrum A B (m : ℝ) M)
    (hf : ∀ y, embed (f y) = A (embed y)) (hg : ∀ y, embed (g y) = B (embed y))
    (x : Vector ℚ n) (sol : A z = embed b) (hε : 0 < ε)
    {k : ℕ} (hk : steps m M ε ≤ k) :
    √(energy A (embed (solve f g b x m M k) - z)) ≤ ε * √(energy A (embed x - z)) := by
  rw [solve_embed hf hg]
  exact h.accuracy _ sol hε hk

end
end MatrixAlgorithms.Chebyshev
