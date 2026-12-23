import Applications.Cut.Uniform.Reference.Branch

/-! A deterministic allowance for either continuation of the first-hit
loop. Charge every possible probe even when the loop stops early. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms RAMLib RAMLib.Online Work
variable {n m k w : ℕ}

theorem probeLoopTime_le (hn : 2 ≤ n) (density : m ≤ n^2) :
    let p := Work.precision n onlineExponent 5
    Walk.batchTime n m (tickets n) p (72*p) ≤ (n+m)*bits n^124 := by
  intro p
  let A := (n+m)*bits n^94
  have h := bits_two hn
  have pos := bits_pos n
  have low : n+m ≤ A := Nat.le_mul_of_pos_right _ (pow_pos pos _)
  have per : Walk.probeTime n m (tickets n) p+2+2 ≤ A*512 := by
    have cost : Walk.time n m (tickets n) p ≤ A*256 := walkTime_le hn density
    unfold Walk.probeTime Walk.solveIntoTime
    omega
  have count : 72*p ≤ bits n^19 := by
    rw [pow_succ]
    unfold p Work.precision onlineExponent
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((by decide : 72*2469 ≤ 2^18).trans (Nat.pow_le_pow_left h _))
  have loop : 72*p*(Walk.probeTime n m (tickets n) p+2+2) ≤ (n+m)*bits n^122 := by
    apply (Nat.mul_le_mul count (per.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left h 9)))).trans_eq
    unfold A
    ring
  have more := Nat.mul_le_mul_left ((n+m)*bits n^122) (Nat.pow_le_pow_left h 2)
  rw [mul_assoc _ _ (bits n^2),← pow_add] at more
  rw [show 122+2 = 124 by rfl] at more
  have live : n+m ≤ (n+m)*bits n^122 := Nat.le_mul_of_pos_right _ (pow_pos pos _)
  unfold Walk.batchTime
  omega

theorem branchTime_le (hn : 2 ≤ n) (density : m ≤ n^2) (len : k ≤ 14*bits n) :
    branchTime n m k ≤ (n+m)*bits n^126 := by
  let p := Work.precision n onlineExponent 5
  let L := 72*p
  let A := (n+m)*bits n^94
  let B := (n+m)*bits n^124
  have h := bits_two hn
  have pos := bits_pos n
  have low : n+m ≤ A := Nat.le_mul_of_pos_right _ (pow_pos pos _)
  have small : (n+m)*bits n ≤ A :=
    Nat.mul_le_mul_left _ (le_self_pow₀ pos (by decide))
  have count : L ≤ bits n^19 := by
    rw [pow_succ]
    unfold L p Work.precision onlineExponent
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((by decide : 72*2469 ≤ 2^18).trans (Nat.pow_le_pow_left h _))
  have samples : m*L ≤ A := (Nat.mul_le_mul (by omega : m ≤ n+m) count).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide)))
  have sort : m*(L*Nat.log 2 L) ≤ A := by
    apply (Nat.mul_le_mul (by omega : m ≤ n+m)
      (Nat.mul_le_mul count ((Nat.log_le_self _ _).trans count))).trans
    rw [← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  have lg : Nat.log 2 n ≤ bits n := by rw [bits,Nat.log2_eq_log_two]; omega
  have nl := (Nat.mul_le_mul (by omega : n ≤ n+m) lg).trans small
  have nk : k*n ≤ 14*A := by
    apply (Nat.mul_le_mul len (by omega : n ≤ n+m)).trans
    rw [mul_assoc,mul_comm (bits n)]
    exact Nat.mul_le_mul_left _ small
  have mk : m*k ≤ 14*A := by
    rw [mul_comm]
    apply (Nat.mul_le_mul len (by omega : m ≤ n+m)).trans
    rw [mul_assoc,mul_comm (bits n)]
    exact Nat.mul_le_mul_left _ small
  have probes : Walk.batchTime n m (tickets n) p L ≤ B := probeLoopTime_le hn density
  have extra : A*2^30 ≤ B := by
    apply (Nat.mul_le_mul_left A (Nat.pow_le_pow_left h 30)).trans_eq
    unfold A B
    rw [mul_assoc,← pow_add]
  have med : m*(Tournament.sortTime L+12) ≤ 103*A := by
    rw [Tournament.sort_bound]
    ring_nf at samples sort ⊢
    omega
  have z : m*(1+2*k) ≤ 29*A := by rw [mul_add,mul_one,mul_left_comm m 2]; omega
  have fast : fastTime n m (k*n) (m*(1+2*k)) ≤ 2*B := by
    change Walk.batchTime n m (tickets n) p L + (10*(m*(Tournament.sortTime L+12)+10)+2) + _ ≤ _
    unfold SparseTests.Pricing.updateTime
    omega
  have slow : GraphAlgorithms.Sweep.residentTime n m ≤ 2*B := by
    unfold GraphAlgorithms.Sweep.residentTime GraphAlgorithms.Sweep.orderedTime
    omega
  have more := Nat.mul_le_mul_left B (Nat.pow_le_pow_left h 2)
  unfold B at more
  rw [mul_assoc _ _ (bits n^2),← pow_add] at more
  rw [show 124+2 = 126 by rfl] at more
  have top := max_le fast slow
  apply (Nat.add_le_add_left top 4).trans
  apply le_trans _ more
  have large : 2 ≤ B := hn.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (pow_pos pos _)))
  clear * - large
  omega

theorem turnTime_le (wide : 2^1 < 2^w) (hn : 2 ≤ n) (density : m ≤ n^2) (len : k ≤ 14*bits n) :
    turnTime (Source.coin w wide) n m k ≤ (n+m)*bits n^127 := by
  have le := (firstWalkTime_le wide hn density).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bits_pos n) (by decide : 121 ≤ 126)))
  apply (Nat.add_le_add le (branchTime_le hn density len)).trans
  rw [← Nat.mul_two,pow_succ _ 126,← mul_assoc]
  exact Nat.mul_le_mul_left _ (bits_two hn)

end UniformCut.RAM.Numerical.Board
