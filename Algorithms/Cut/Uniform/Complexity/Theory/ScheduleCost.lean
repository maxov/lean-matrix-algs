/-
Finite bounds for the actual round counter and the three families of solves.
The bit length b satisfies 2^(b-1) ≤ n < 2^b, so powers of b are polylogarithmic.
-/
import Algorithms.Cut.Uniform.Experiment.Theory.Observed
noncomputable section
namespace UniformCut.Work
open RealCut
variable {V E I : Type}

def bits (n : ℕ) := n.log2 + 1

theorem width (n : ℕ) : n < 2 ^ bits n := Nat.lt_log2_self
theorem width_min {n : ℕ} (hn : 0 < n) : 2 ^ bits n ≤ 2*n := by
  rw [bits, pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le hn.ne')
theorem bits_pos (n : ℕ) : 0 < bits n := Nat.succ_pos _

theorem rate_calls (vs : List V) : RealCut.iters vs ≤ bits vs.length := by
  refine max_le (bits_pos _) (Nat.find_min' (iter_exists vs) ?_)
  have h := Nat.pow_le_pow_right (n:=2) (by decide)
    (Nat.lt_two_pow_self (n:=bits vs.length)).le
  exact_mod_cast (width vs.length).le.trans h

theorem fuel_bound {K : ℝ} {P : ℕ} (h : K ≤ P) : fuel K ≤ P := by
  apply Nat.find_min'
  exact lt_of_le_of_lt h (by exact_mod_cast Nat.lt_two_pow_self (n:=P))

theorem log2_bound {x : ℝ} {k : ℕ} (pos : 0 < x) (h : x ≤ 2^k) : Real.log x ≤ k := by
  have two : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (Real.log_le_log pos h).trans ?_
  rw [Real.log_pow]
  exact (mul_le_mul_of_nonneg_left two (by positivity : (0:ℝ) ≤ k)).trans_eq (mul_one _)

/-- A partition layout with at most P levels has at most m+nP tests. -/
theorem test_bits {n m N P : ℕ} (size : N ≤ m + n*P) (density : m ≤ n^2)
    (b : bits n ≤ P) : 2*N ≤ 2^(4*P) := by
  have np := (width n).le.trans (Nat.pow_le_pow_right (by decide) b)
  have pp := (Nat.lt_two_pow_self (n:=P)).le
  have mm := density.trans (Nat.pow_le_pow_left np 2)
  have mix := Nat.mul_le_mul np pp
  have pos := (bits_pos n).trans_le b
  calc
    2*N ≤ 2*((2^P)^2 + (2^P)*(2^P)) := Nat.mul_le_mul_left _ (size.trans (Nat.add_le_add mm mix))
    _ = 2^(2+P*2) := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem round_bound {n : ℕ} (es : List E) (is : List I) {K : ℝ} {P : ℕ}
    (hk : 1 ≤ K) (top : K ≤ P) (ne : is ≠ [])
    (size : (tests es is).length ≤ es.length + n*P) (density : es.length ≤ n^2)
    (b : bits n ≤ P) : rounds (tests es is) K ≤ 4*P^3 := by
  have bits' := test_bits size density b
  have len : 0 < (tests es is).length := by
    have := List.length_pos_iff.mpr ne
    simp [tests]; omega
  have log : Real.log (2*((tests es is).length:ℝ)) ≤ ((4*P:ℕ):ℝ) :=
    log2_bound (by positivity) (by exact_mod_cast bits')
  apply Nat.ceil_le.mpr
  have nn : 0 ≤ K := by linarith
  calc
    _ ≤ K*K*((4*P:ℕ):ℝ) := mul_le_mul_of_nonneg_left log (by positivity)
    _ ≤ (P:ℝ)*P*((4*P:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (mul_self_le_mul_self nn top) (by positivity)
    _ = _ := by push_cast; ring

theorem limit_bound {n : ℕ} (es : List E) (is : List I) {K : ℝ} {P : ℕ}
    (hk : 1 ≤ K) (top : K ≤ P) (ne : is ≠ [])
    (size : (tests es is).length ≤ es.length + n*P) (density : es.length ≤ n^2)
    (b : bits n ≤ P) : Observed.limit es is K ≤ 5*P^3 := by
  have h1 := round_bound es is hk top ne size density b
  have h2 := fuel_bound top
  have h3 : P ≤ P^3 := by
    simpa using (Nat.pow_le_pow_right ((bits_pos n).trans_le b) (by decide : 1 ≤ 3))
  unfold Observed.limit
  omega

/-- d controls the quality and number of partitions. c controls failure n^(-c). -/
def precision (n d c : ℕ) := (3*d+c+4) * bits n

theorem precision_ge (n d c : ℕ) : bits n ≤ precision n d c :=
  Nat.le_mul_of_pos_left (bits n) (by omega : 0 < 3*d+c+4)

theorem risk_room {n d c L : ℕ} (bound : L ≤ 5*(bits n^d)^3) :
    3*L*n^c ≤ 2^precision n d c := by
  let b := bits n
  have pos : 0 < b := bits_pos _
  have pd := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=b)).le d
  have nc := Nat.pow_le_pow_left (width n).le c
  calc
    3*L*n^c ≤ 3*(5*((2^b)^d)^3)*((2^b)^c) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (bound.trans
        (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left pd 3)))) nc
    _ ≤ 2^4 * (((2^b)^d)^3 * ((2^b)^c)) := by
      have h : 3*5 ≤ (2:ℕ)^4 := by decide
      convert Nat.mul_le_mul_right (((2^b)^d)^3 * ((2^b)^c)) h using 1; ring
    _ = 2^(4 + b*d*3 + b*c) := by rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]; ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change 4 + b*d*3 + b*c ≤ (3*d+c+4)*b
      nlinarith

theorem precision_polynomial {n d c : ℕ} (hn : 0 < n) :
    2^(7 * precision n d c + 3) ≤ 8 * (2*n)^(7*(3*d+c+4)) := by
  rw [precision, pow_add, ← mul_assoc, mul_comm, mul_comm (7 * _) (bits n), pow_mul]
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (width_min hn) _)

end UniformCut.Work
