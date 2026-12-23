module
public import Algorithms.Foundations.Arithmetic.BitWidth
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Natural logarithm bounds from the binary width of a positive
integer. Only the integer width appears in the arithmetic estimates. -/
@[expose] public section
noncomputable section
namespace RAMLib.Approximation

theorem log_width {n : ℕ} (hn : 0 < n) :
    let b := ((n.log2+1:ℕ):ℝ)
    69*b/100 ≤ Real.log (2*n) ∧ Real.log n ≤ 7*b/10 ∧ b ≤ n := by
  intro b
  have lo : (2:ℝ)^(n.log2+1) ≤ 2*n := by
    have h := Nat.log2_self_le hn.ne'
    rw [pow_succ,mul_comm]
    exact_mod_cast Nat.mul_le_mul_left 2 h
  have hi : (n:ℝ) ≤ (2:ℝ)^(n.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n := n)).le
  have left := Real.log_le_log (by positivity) lo
  have right := Real.log_le_log (by positivity) hi
  rw [Real.log_pow] at left right
  have p : 0 ≤ b := by unfold b; positivity
  have l := mul_le_mul_of_nonneg_left (show (69:ℝ)/100 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) p
  have h := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ (7:ℝ)/10 by
    linarith [Real.log_two_lt_d9]) p
  refine ⟨le_trans ?_ left,le_trans right ?_,?_⟩
  · unfold b at l; linarith only [l]
  · unfold b at h; linarith only [h]
  unfold b
  exact_mod_cast (Nat.lt_two_pow_self (n := n.log2)).trans_le (Nat.log2_self_le hn.ne')

theorem log_le_clog {n : ℕ} (hn : 0 < n) : Real.log n ≤ (Nat.clog 2 n : ℝ) := by
  have ub : (n:ℝ) ≤ (2:ℝ)^Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two n
  refine (Real.log_le_log (by positivity) ub).trans ?_
  rw [Real.log_pow]
  exact (mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg _)).trans_eq (mul_one _)

end RAMLib.Approximation
