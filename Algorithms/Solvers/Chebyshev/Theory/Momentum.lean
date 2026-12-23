import Algorithms.Solvers.Chebyshev.Theory.Iteration
import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring

/-!
# Chebyshev iteration with a stored displacement

The machine uses one loop body from the first correction onwards.
The two normalizations are doubled after the first pass. This replaces
the special first update by one extra scalar initialized to two.
-/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.Momentum

variable {n : ℕ} (A B : Vec n → Vec n) (b x : Vec n) (m M : ℝ)

def prior : ℕ → ℝ
  | 0 => 0
  | i+1 => 2 * weight m M i

def current : ℕ → ℝ
  | 0 => 1
  | i+1 => 2 * weight m M (i+1)

def c (i : ℕ) := (M-m)^2 * prior m M i
def d (i : ℕ) := 2 * (M+m) * current m M i - c m M i

theorem d_eq (i : ℕ) : d m M i = 2 * weight m M (i+1) := by
  cases i with
  | zero => simp [d, current, c, prior, weight]
  | succ i =>
    rw [d, c, prior, current, weight]
    ring

def delta (i : ℕ) := solve A B b x m M i - solve A B b x m M (i-1)

theorem delta_zero : delta A B b x m M 0 = 0 := sub_self _

theorem add_delta (i : ℕ) :
    solve A B b x m M i + delta A B b x m M (i+1) = solve A B b x m M (i+1) :=
  add_sub_cancel _ _

private theorem ratio (u v : ℝ) : (2*u)/(2*v) = v⁻¹ * u := by
  rw [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0), div_eq_mul_inv, mul_comm]

/-- The two coefficients use total division. No spectral validity assumption is needed. -/
theorem delta_succ (i : ℕ) :
    delta A B b x m M (i+1) =
      (c m M i / d m M i) • delta A B b x m M i +
      ((4 * current m M i) / d m M i) • B (b - A (solve A B b x m M i)) := by
  rw [d_eq]
  cases i with
  | zero =>
    rw [delta_zero, smul_zero, zero_add, current, weight, mul_one,
      show (4:ℝ) = 2*2 by norm_num, ratio, mul_smul, delta, solve_one]
    simp [solve_zero]
  | succ i =>
    rw [delta, solve_succ_succ]
    simp only [Nat.add_sub_cancel, add_sub_cancel_left, smul_add, c, prior, current,
      show (M-m)^2 * (2 * weight m M i) = 2 * ((M-m)^2 * weight m M i) by ring,
      show 4 * (2 * weight m M (i+1)) = 2 * (4 * weight m M (i+1)) by ring,
      ratio, mul_smul]
    exact add_comm _ _

end MatrixAlgorithms.Chebyshev.Momentum
