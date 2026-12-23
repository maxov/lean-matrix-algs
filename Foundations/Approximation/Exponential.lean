module
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A finite arithmetic approximation to exp on a bounded interval.
Comparing a term to the series at twice the radius avoids any
asymptotic estimates for factorials. -/
@[expose] public section
noncomputable section
namespace RAMLib.Approximation
open Real Finset

def terms (radius bits : ℕ) := 2*radius+bits+1

theorem exp_error {x : ℝ} {r : ℕ} (bound : 2*|x| ≤ r) (b : ℕ) :
    |exp x - ∑ i ∈ range (terms r b), x^i / i.factorial| ≤ 1/2^b := by
  let n := terms r b
  have small : ‖(x:ℂ)‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    unfold n terms
    push_cast
    linarith
  have err := Complex.exp_bound' small
  have real : |exp x - ∑ i ∈ range n, x^i / i.factorial| ≤ |x|^n / n.factorial * 2 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    simpa only [Complex.norm_real,Real.norm_eq_abs] using err
  have step : 2^n * (|x|^n / n.factorial) ≤ (2:ℝ)^(2*r) := by
    rw [← mul_div_assoc,← mul_pow]
    refine (Real.pow_div_factorial_le_exp _ (by positivity) n).trans ?_
    have h := Real.exp_le_exp.mpr bound
    rw [← mul_one (r:ℝ),exp_natCast_mul] at h
    rw [pow_mul]
    exact h.trans (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) _)
  refine real.trans ?_
  rw [show 2^n = (2:ℝ)^(2*r) * 2^b * 2 by unfold n terms; rw [pow_succ,pow_add]] at step
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(2*r))
  linarith only [step]

end RAMLib.Approximation
