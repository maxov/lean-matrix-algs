import Algorithms.Solvers.Chebyshev.Theory

/-! Termination by the exact Chebyshev error factor. The loop can compare
two field values without computing a square root or logarithm. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev

variable {m M ε : ℝ} (hm : 0 < m) (hM : m ≤ M) (he : 0 < ε)

include hm hM he

omit he in
private theorem test_of_ratio {k : ℕ} (small : 2 * ratio m M ^ k ≤ ε) :
    (M-m)^k ≤ ε * weight m M k := by
  rw [← div_le_iff₀ (weight_pos hm hM _), normalized_eq hm hM]
  have := ratio_nonneg hm hM
  exact (div_le_self (by positivity) (by linarith [sq_nonneg (ratio m M ^ k)])).trans small

private theorem eventually :
    ∃ i : ℕ, (M-m)^i ≤ ε * weight m M i :=
  ⟨_,test_of_ratio hm hM (ratio_pow_le hm hM he le_rfl)⟩

/-- Least index at which the worst-case energy-norm factor meets the tolerance. -/
def stopIndex (hm : 0 < m) (hM : m ≤ M) (he : 0 < ε) : ℕ :=
  Nat.find (eventually hm hM he)

theorem stopIndex_le_of_ratio {k : ℕ} (small : 2 * ratio m M ^ k ≤ ε) :
    stopIndex hm hM he ≤ k :=
  Nat.find_min' _ (test_of_ratio hm hM small)

theorem stopIndex_le : stopIndex hm hM he ≤ steps m M ε :=
  stopIndex_le_of_ratio hm hM he (ratio_pow_le hm hM he le_rfl)

theorem stopIndex_spec :
    (M-m) ^ stopIndex hm hM he ≤ ε * weight m M (stopIndex hm hM he) :=
  Nat.find_spec (eventually hm hM he)

theorem before_stop {i : ℕ} (lt : i < stopIndex hm hM he) :
    ε * weight m M i < (M-m)^i :=
  lt_of_not_ge (Nat.find_min (eventually hm hM he) lt)

theorem stopIndex_eq {k : ℕ} (sufficesAt : (M-m)^k ≤ ε * weight m M k)
    (early : ∀ i < k, ε * weight m M i < (M-m)^i) : stopIndex hm hM he = k := by
  apply le_antisymm (Nat.find_min' _ sufficesAt)
  exact le_of_not_gt fun h => (early _ h).not_ge (stopIndex_spec hm hM he)

theorem stopIndex_zero (large : 1 ≤ ε) : stopIndex hm hM he = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' _ (by simpa [weight] using large :
    (M-m) ^ 0 ≤ ε * weight m M 0))

/-- The stopping criterion gives the desired norm accuracy even when it
succeeds before the conservative logarithmic schedule. -/
theorem Spectrum.stopped {n : ℕ} {A B : Vec n →ₗ[ℝ] Vec n} (h : Spectrum A B m M)
    {b y : Vec n} (x : Vec n) (sol : A y = b) :
    Real.sqrt (energy A (solve A B b x m M (stopIndex hm hM he) - y)) ≤
      ε * Real.sqrt (energy A (x-y)) := by
  let k := stopIndex hm hM he
  have nonneg := ratio_nonneg hm hM
  have small := (div_le_iff₀ (weight_pos hm hM k)).mpr (stopIndex_spec hm hM he)
  rw [normalized_eq hm hM] at small
  apply (Real.sqrt_le_sqrt (h.convergence x sol k)).trans
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg _)

end MatrixAlgorithms.Chebyshev
