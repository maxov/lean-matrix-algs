import Algorithms.Matrix.JohnsonLindenstrauss.Theory

/-!
# Selecting a projection dimension with field operations

Test δ(1+ε²/8)ᵏ ≥ 2q starting at k = 1. The first passing dimension
meets the exponential tail estimate with a constant of at most nine
in front of log(2q/δ)/ε². The test remains valid for an empty family.
-/
noncomputable section
namespace MatrixAlgorithms.JL.Dimension
open Real
variable {ε δ : ℝ} (q : ℕ) (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ)

def rate (ε : ℝ) := 1 + ε^2/8

def upper (q : ℕ) (ε δ : ℝ) := max 1 ⌈9 * log (2 * q / δ) / ε^2⌉₊

private theorem growth (he : 0 < ε) (small : ε ≤ 1) :
    ε^2/9 ≤ log (rate ε) := by
  have pos : 0 < rate ε := by unfold rate; positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at h
  have le : ε^2/9 ≤ 1 - (rate ε)⁻¹ := by
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ pos]
    have sq : ε^2 ≤ 1 := by nlinarith
    unfold rate
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr sq)]
  linarith

include he small hd
private theorem enough : 2 * q ≤ δ * rate ε ^ upper q ε δ := by
  have pos : 0 < rate ε := by unfold rate; positivity
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using (mul_nonneg hd.le (pow_nonneg pos.le (upper 0 ε δ)))
  have le : 9 * log (2 * q / δ) / ε^2 ≤ upper q ε δ :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [mul_comm δ, ← div_le_iff₀ hd,
    ← log_le_log_iff (by positivity) (by positivity), log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (growth he small) (Nat.cast_nonneg _))
  linarith [(div_le_iff₀ (by positivity : 0 < ε^2)).mp le]

private theorem exists_bound : ∃ i : ℕ, 2 * q ≤ δ * rate ε ^ (i+1) := by
  refine ⟨upper q ε δ - 1,?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ upper q ε δ from le_max_left ..)]
  exact enough q he small hd

/-- The number of multiplications after initialization at dimension one. -/
def rounds (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ) :=
  Nat.find (exists_bound q he small hd)

def count (he : 0 < ε) (small : ε ≤ 1) (hd : 0 < δ) := rounds q he small hd + 1

theorem pass : 2 * q ≤ δ * rate ε ^ count q he small hd :=
  Nat.find_spec (exists_bound q he small hd)

theorem before {i : ℕ} (early : i < rounds q he small hd) :
    δ * rate ε ^ (i+1) < 2 * q :=
  lt_of_not_ge (Nat.find_min (exists_bound q he small hd) early)

theorem count_le : count q he small hd ≤ upper q ε δ := by
  have pos : 1 ≤ upper q ε δ := le_max_left ..
  rw [count, ← Nat.le_sub_iff_add_le pos]
  apply Nat.find_min' (exists_bound q he small hd)
  rw [Nat.sub_add_cancel pos]
  exact enough q he small hd

theorem rows_le : rows q ε δ ≤ count q he small hd := by
  have pos : 0 < rate ε := by unfold rate; positivity
  rw [rows,max_le_iff]
  refine ⟨Nat.succ_pos _, Nat.ceil_le.mpr ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have h := pass q he small hd
  rw [mul_comm δ, ← div_le_iff₀ hd,
    ← log_le_log_iff (by positivity) (by positivity), log_pow] at h
  have le := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos)
    (Nat.cast_nonneg (α := ℝ) (count q he small hd))
  rw [div_le_iff₀ (by positivity)]
  unfold rate at h le
  linarith

end MatrixAlgorithms.JL.Dimension
