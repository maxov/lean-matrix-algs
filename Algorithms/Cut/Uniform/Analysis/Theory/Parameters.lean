import Algorithms.Foundations.Approximation.Logarithm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt

/-! Arithmetic scale parameters. For b binary digits, 7b/10 bounds
the entropy. Rounding 38√b upwards and dividing by 16 leaves room
between the squared lower bound 8ℓ and the original 9 log(2n). -/
noncomputable section
namespace UniformCut.RealCut
open RAMLib.Approximation
variable {V : Type}

def entropyScale (b : ℕ) : ℝ := 7*b/10
def sweepScale (b : ℕ) : ℝ := ((Nat.sqrt (1444*b):ℝ)+1)/16
def ell (vs : List V) := entropyScale (vs.length.log2+1)
def factor (vs : List V) := sweepScale (vs.length.log2+1)

theorem scale_bounds {b : ℕ} (hb : 0 < b) :
    1 ≤ 2 * sweepScale b ∧ 8 * entropyScale b ≤ sweepScale b * sweepScale b ∧
    (sweepScale b)^2 ≤ 6*b := by
  let s : ℝ := Nat.sqrt (1444*b)
  have h : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 ≤ s := by unfold s; positivity
  have lo : 1444*(b:ℝ) < (s+1)^2 := by
    unfold s
    exact_mod_cast Nat.lt_succ_sqrt' (1444*b)
  have hi : s^2 ≤ 1444*(b:ℝ) := by
    unfold s
    exact_mod_cast Nat.sqrt_le' (1444*b)
  have bound : s ≤ 38*b := by nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) b)]
  change 1 ≤ 2*((s+1)/16) ∧ 8*(7*b/10) ≤ (s+1)/16*((s+1)/16) ∧ ((s+1)/16)^2 ≤ 6*b
  constructor
  · nlinarith
  constructor <;> linarith

theorem factor_le (vs : List V) (hn : 0 < vs.length) :
    factor vs ≤ 3 * Real.sqrt (Real.log (2 * (vs.length:ℝ))) := by
  have l := (log_width hn).1
  have nn : 0 ≤ Real.log (2 * (vs.length:ℝ)) := le_trans (by positivity) l
  have sq := Real.sq_sqrt nn
  have ub := (scale_bounds (Nat.succ_pos vs.length.log2)).2.2
  unfold factor
  nlinarith [Real.sqrt_nonneg (Real.log (2 * (vs.length:ℝ)))]

theorem entropy_bounds (vs : List V) (hn : 0 < vs.length) :
    1/2 ≤ ell vs ∧ ell vs ≤ 2 * vs.length ∧ Real.log vs.length ≤ ell vs ∧
    2 * factor vs ≤ 12 * vs.length := by
  obtain ⟨_,log,le⟩ := log_width hn
  have h : (1:ℝ) ≤ ↑(vs.length.log2+1:ℕ) := by exact_mod_cast Nat.succ_pos _
  have ub := (scale_bounds (Nat.succ_pos vs.length.log2)).2.2
  unfold ell entropyScale factor
  refine ⟨by linarith,by linarith,log,?_⟩
  nlinarith

end UniformCut.RealCut
