import Algorithms.Graph.MaxFlow.Accelerated.Verified
import Foundations.Arithmetic.PowerBound

/-! Separate the tolerance-independent construction and repair from the
accelerated decisions. The iteration count is linear in the dyadic inverse
tolerance. The two logarithmic factors pay for bisection and arithmetic
precision respectively. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
open MatrixAlgorithms RAMLib PowerBound
variable {n m k b L y : ℕ}

private theorem fixed_rate (lo : b+1 ≤ L) :
    buildRate b + (3600 + b*(gameRate (bits b) (width b)+64)) ≤ 2^160*L^17 := by
  have pos : 0 < L := by omega
  have c (x k : ℕ) (h : x ≤ 2^k) := PowerBound.const L h
  have hb : PowerBound L b 0 1 := by simp [PowerBound]; omega
  have hw : PowerBound L (width b) 58 7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hbits : PowerBound L (bits b) 4 1 := by unfold PowerBound bits; norm_num; omega
  have turns := ((c 8 3 (by decide)).mul hbits).mul (hw.pow 2)
  have per : PowerBound L (840+38*bits b) 11 1 := by
    unfold PowerBound bits
    norm_num
    omega
  have game := ((c 300 9 (by decide)).add (turns.mul per) pos).add (c 64 6 (by decide)) pos
  have setup : PowerBound L (buildRate b) 11 1 := by
    unfold PowerBound buildRate boundaryRate
    norm_num
    omega
  exact (setup.add ((c 3600 12 (by decide)).add (hb.mul game) pos) pos).weaken pos
    (by decide) (by decide)

private theorem iterations_bound (lo : b+1 ≤ L) (hn : n ≤ 2^b) :
    unitIters n b ≤ 2^69*L^8 := by
  have hc : columns n b < 2^(b+b+2) := by
    have prod := Nat.mul_le_mul (show b+1 ≤ 2^b from Nat.lt_two_pow_self) hn
    rw [← pow_add] at prod
    rw [columns,pow_add _ _ 2]
    have := Nat.two_pow_pos (b+b)
    omega
  have lg : (columns n b).log2+1 ≤ 2*L := by
    by_cases z : columns n b = 0
    · simp [z]; omega
    have := (Nat.log2_lt z).mpr hc
    omega
  have hw : width b ≤ 2^58*L^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 hw) lg).trans_eq (by ring)

private theorem precision_bound (lo : b+1 ≤ L) (hn : n ≤ 2^b) :
    precision n b ≤ 71+10*L := by
  have le := iterations_bound lo hn
  have lg : (unitIters n b).log2 ≤ 69+8*L := by
    by_cases z : unitIters n b = 0
    · simp [z]
    apply Nat.lt_succ_iff.mp
    rw [Nat.log2_lt z,pow_succ _ (69+8*L),pow_add, mul_comm 8 L, pow_mul]
    have cmp := Nat.mul_le_mul_left (2^69) (Nat.pow_le_pow_left
      (Nat.lt_two_pow_self.le : L ≤ 2^L) 8)
    omega
  unfold precision
  omega

private theorem decision_rate {ε : ℝ} (lo : b+1 ≤ L) (hn : n ≤ 2^b) (bp : 0 < b)
    (eq : y = Setup.inverse ε) :
    let j := iterations (width b) y (columns n b)
    let a := RAMLib.BoxSimplex.squarings b j
    5000 + 19*bits b + j*(3000+48*a) ≤ 2^84*L^8*y*(L+y.log2+4) := by
  subst y
  let y := Setup.inverse ε
  have yp : 0 < y := Setup.inverse_pos ε
  have lp : 0 < L := by omega
  intro j a
  have steps : j ≤ 2^69*L^8*y := by
    rw [show j = unitIters n b * y from iters ..]
    exact Nat.mul_le_mul_right _ (iterations_bound lo hn)
  have prec : 3000+48*a ≤ 2^14*(L+y.log2+4) := by
    have val : a = precision n b+y.log2 := squarings n b bp ε
    have := precision_bound lo hn
    omega
  have unroll : j*(3000+48*a) ≤ 2^83*L^8*y*(L+y.log2+4) :=
    (Nat.mul_le_mul steps prec).trans_eq (by ring)
  have one : 1 ≤ L^8*y := Nat.mul_pos (Nat.pow_pos lp) yp
  have le := Nat.mul_le_mul_right (L+y.log2+4) one
  change _ ≤ 2^84*L^8*y*(L+y.log2+4)
  rw [Nat.mul_assoc (2^83),Nat.mul_assoc (2^83)] at unroll
  rw [Nat.mul_assoc (2^84),Nat.mul_assoc (2^84)]
  unfold bits
  omega

theorem rate_bound {ε : ℝ} (lo : b+1 ≤ L) (hn : n ≤ 2^b) (bp : 0 < b)
    (eq : y = Setup.inverse ε) :
    rate (bits b) (width b) b y (columns n b) ≤
      2^160*L^17 + (L+y.log2+4)*(2^84*L^8*y*(L+y.log2+4)) :=
  Nat.add_le_add (fixed_rate lo)
    (Nat.mul_le_mul (by unfold calls; omega) (decision_rate lo hn bp eq))

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Accelerated
