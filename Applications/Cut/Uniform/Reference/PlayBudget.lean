import Applications.Cut.Uniform.Reference.Play
import Applications.Cut.Uniform.Reference.BranchBudget

/-! Total time for the adaptive controller, including rebuilding the
request on every nonterminal iteration and reading both final scores. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open Work RAMLib RAMLib.Online
variable {n m k w : ℕ}

theorem repriceTime_le (hn : 2 ≤ n) (len : k ≤ 14*bits n) :
    repriceTime n m k + 6 ≤ (n+m)*bits n^127 := by
  let A := (n+m)*bits n
  have lo := bits_two hn
  have e : bits n ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have low : n+m ≤ A := Nat.le_mul_of_pos_right _ (by omega)
  have nk : k*n ≤ 14*A := by
    apply (Nat.mul_le_mul len (by omega : n ≤ n+m)).trans
    rw [mul_assoc,mul_comm (bits n)]
  have mk : m*k ≤ 14*A := by
    rw [mul_comm]
    apply (Nat.mul_le_mul len (by omega : m ≤ n+m)).trans
    rw [mul_assoc,mul_comm (bits n)]
  have z : m*(1+2*k) ≤ 29*A := by rw [mul_add,mul_one,mul_left_comm m 2]; omega
  calc
    _ ≤ A*2^16 := by
      unfold repriceTime SparseTests.Pricing.cost SparseTests.Pricing.time Assembly.time
      omega
    _ ≤ A*bits n^16 := Nat.mul_le_mul_left A (Nat.pow_le_pow_left lo _)
    _ ≤ _ := by
      unfold A
      rw [mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bits_pos n) (by decide))

set_option exponentiation.threshold 4096 in
theorem playTime_le (wide : 2^1 < 2^w) (hn : 2 ≤ n) (density : m ≤ n^2)
    (len : k ≤ 14*bits n) :
    playTime (Source.coin w wide) n m k + 1 ≤ (n+m)*bits n^2592 := by
  let A := (n+m)*bits n^127
  let B := (bits n^onlineExponent)^3
  have pos := bits_pos n
  have lo := bits_two hn
  have small : n+m ≤ A := Nat.le_mul_of_pos_right _ (pow_pos pos _)
  have big : (n+m)*2^8 ≤ A :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 8)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide)))
  have cmp : compareTime n m + 23 ≤ A := by unfold compareTime; omega
  have one : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by unfold B; positivity)
  have left : turnTime (Source.coin w wide) n m k ≤ A := turnTime_le wide hn density len
  have right : repriceTime n m k+6 ≤ A := repriceTime_le hn len
  have body : iterationTime (Source.coin w wide) n m k+2 ≤ 2*A := by unfold iterationTime; omega
  have times : 5*B*(iterationTime (Source.coin w wide) n m k+2) ≤ 10*(A*B) :=
    (Nat.mul_le_mul_left _ body).trans_eq (by ring)
  calc
    _ ≤ A*B*2^5 := by
      have low : A ≤ A*B := Nat.le_mul_of_pos_right _ one
      have high : 2*B ≤ A*B := Nat.mul_le_mul_right _ (by omega)
      unfold playTime countTime
      unfold B at *
      omega
    _ ≤ A*B*bits n^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)
    _ = _ := by
      unfold A B onlineExponent
      rw [← pow_mul,mul_assoc (n+m),← pow_add,mul_assoc,← pow_add]

end UniformCut.RAM.Numerical.Board
