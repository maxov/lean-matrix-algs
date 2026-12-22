import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Trial
import Algorithms.Laplacian.Elimination.Theory.Parameters

/-! Bit width for polynomial graph size and confidence. Only the
resolution of the random grid enters the entropy cost. -/
namespace GraphAlgorithms.Elim.Incidence.Discrete
variable {n m k a b : ℕ}

private theorem product (x y : ℕ) :
    Nat.clog 2 (x*y) ≤ Nat.clog 2 x + Nat.clog 2 y := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

private theorem sum (x y : ℕ) :
    Nat.clog 2 (x+y) ≤ Nat.clog 2 x + Nat.clog 2 y + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have hx := (Nat.le_pow_clog (by decide : 1 < 2) x).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (Nat.clog 2 y)))
  have hy := (Nat.le_pow_clog (by decide : 1 < 2) y).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ (Nat.clog 2 x)))
  omega

theorem bits_le (n m k : ℕ) :
    bits n m (logCopies n k) k ≤ 40*levels n k + 2*Nat.clog 2 m := by
  let M := (m+n)*logCopies n k
  let l := levels n k
  have one : Nat.clog 2 1 = 0 := by decide
  have two : Nat.clog 2 2 = 1 := by decide
  have big : Nat.clog 2 1024 = 10 := by decide
  have hl : Nat.clog 2 l ≤ l := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hM : Nat.clog 2 M ≤ Nat.clog 2 m + Nat.clog 2 n + 11 + 2*l := by
    have r : logCopies n k = 1024*(l*l) := by rw [logCopies,pow_two]
    unfold M
    rw [r]
    have := product (m+n) (1024*(l*l))
    have := product 1024 (l*l)
    have := product l l
    have := sum m n
    omega
  change 1 + Nat.clog 2 (2*k*n*(n+1+2*M*M)) ≤ 40*l + _
  have := product (2*k*n) (n+1+2*M*M)
  have := product (2*k) n
  have := product 2 k
  have := sum (n+1) (2*M*M)
  have := sum n 1
  have := product (2*M) M
  have := product 2 M
  have : l = 1 + Nat.clog 2 n + Nat.clog 2 k := rfl
  omega

def bitFactor (a b : ℕ) := 40*(1+a)+2*b

theorem bits_polynomial (hk : k ≤ n^a) (hm : m ≤ n^b) :
    bits n m (logCopies n k) k ≤ bitFactor a b * (1+Nat.clog 2 n) := by
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) b
  rw [← pow_mul'] at h
  have small := Nat.clog_le_of_le_pow (hm.trans h)
  have := levels_polynomial hk
  refine (bits_le n m k).trans ?_
  unfold bitFactor
  rw [add_mul,mul_assoc,mul_assoc 2 b,mul_add b]
  omega

end GraphAlgorithms.Elim.Incidence.Discrete
