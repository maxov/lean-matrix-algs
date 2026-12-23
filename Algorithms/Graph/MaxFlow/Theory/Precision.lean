import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The dyadic inverse tolerance shared by both maximum-flow schedules. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Setup
variable {ε : ℝ}

def exponent (ε : ℝ) := Nat.clog 2 ⌈1/ε⌉₊

def inverse (ε : ℝ) := 2^exponent ε

theorem inverse_pos (ε : ℝ) : 0 < inverse ε := Nat.two_pow_pos _

theorem inverse_ge (ε : ℝ) : 1/ε ≤ inverse ε :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog Nat.one_lt_two _))

theorem inverse_lt (pos : 0 < ε) (hi : ε ≤ 1) : (inverse ε : ℝ) < 2/ε := by
  unfold inverse
  cases h : exponent ε with
  | zero =>
    norm_num
    rw [lt_div_iff₀ pos]
    linarith
  | succ k =>
    have lt : k < exponent ε := by omega
    rw [exponent,Nat.lt_clog_iff_pow_lt Nat.one_lt_two,Nat.lt_ceil] at lt
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)/ε = 1/ε*2 by ring]
    exact mul_lt_mul_of_pos_right lt (by norm_num)

end GraphAlgorithms.Congestion.Network.MaxFlow.Setup
