import Algorithms.Solvers.Chebyshev.Theory.Iteration
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalization and the exact Chebyshev error factor

The characteristic roots of the weight recurrence are m(√κ ± 1)².
This form also covers a singleton spectral interval without a special case.
-/
namespace MatrixAlgorithms.Chebyshev
noncomputable section

variable {m M : ℝ}

def ratio (m M : ℝ) := (Real.sqrt (M / m) - 1) / (Real.sqrt (M / m) + 1)

theorem sqrt_condition (hm : 0 < m) (hM : m ≤ M) : 1 ≤ Real.sqrt (M / m) := by
  simpa using Real.sqrt_le_sqrt ((one_le_div hm).mpr hM)

theorem ratio_nonneg (hm : 0 < m) (hM : m ≤ M) : 0 ≤ ratio m M :=
  div_nonneg (sub_nonneg.mpr (sqrt_condition hm hM)) (by positivity)

theorem ratio_lt_one (m M : ℝ) : ratio m M < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

private theorem characteristic (hm : 0 < m) (hM : m ≤ M) :
    m * Real.sqrt (M / m)^2 = M := by
  rw [Real.sq_sqrt (div_nonneg (hm.le.trans hM) hm.le), mul_div_cancel₀ _ hm.ne']

theorem weight_eq (hm : 0 < m) (hM : m ≤ M) (k : ℕ) :
    weight m M k =
      ((m * (Real.sqrt (M / m) + 1)^2)^k + (m * (Real.sqrt (M / m) - 1)^2)^k) / 2 := by
  let a := m * (Real.sqrt (M / m) + 1)^2
  let b := m * (Real.sqrt (M / m) - 1)^2
  have sum : 2 * (M + m) = a + b := by
    unfold a b
    linarith only [characteristic hm hM]
  have prod : (M - m)^2 = a * b := by
    have e : M - m = m * (Real.sqrt (M / m) + 1) * (Real.sqrt (M / m) - 1) := by
      linarith only [characteristic hm hM]
    rw [e]
    unfold a b
    ring
  change weight m M k = (a^k + b^k) / 2
  induction k using Nat.twoStepInduction with
  | zero => norm_num [weight]
  | one => rw [weight, pow_one, pow_one]; linarith only [sum]
  | more k hk hk' =>
    rw [weight, hk, hk', sum, prod, pow_succ a (k+1), pow_succ b (k+1), pow_succ a, pow_succ b]
    ring

theorem weight_pos (hm : 0 < m) (hM : m ≤ M) (k : ℕ) : 0 < weight m M k := by
  rw [weight_eq hm hM]
  positivity

theorem normalized_eq (hm : 0 < m) (hM : m ≤ M) (k : ℕ) :
    (M - m)^k / weight m M k = 2 * ratio m M ^ k / (1 + (ratio m M ^ k)^2) := by
  let a := m * (Real.sqrt (M / m) + 1)^2
  have e : M - m = a * ratio m M := by
    unfold a ratio
    field_simp
    linarith only [characteristic hm hM]
  have f : m * (Real.sqrt (M / m) - 1)^2 = a * (ratio m M)^2 := by
    unfold a ratio
    field_simp
  rw [weight_eq hm hM, f, e, mul_pow a (ratio m M) k, mul_pow a (ratio m M ^ 2) k, pow_right_comm (ratio m M) 2 k]
  change a^k * ratio m M^k / ((a^k + a^k * (ratio m M^k)^2) / 2) = _
  have ha : 0 < a := by unfold a; positivity
  field_simp

end
end MatrixAlgorithms.Chebyshev
