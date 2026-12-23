import Applications.Discrepancy.Gaussian.Theory.Charpoly
import Mathlib.Algebra.Polynomial.Taylor

/-! Translate a polynomial by x using a running binomial multiplier.
The division updates the multiplier only for degrees k ≥ j, so its
denominator k+1−j is always positive, even for the first term. -/
namespace MatrixDiscrepancy.Gaussian.Exact.Translation
open Matrix
variable {n m i j k : ℕ} {x : ℚ} {A : Table n}

def weight (x : ℚ) (j k : ℕ) := (k.choose j : ℚ)*x^(k-j)

@[simp] theorem weight_self (x : ℚ) (j : ℕ) : weight x j j = 1 := by simp [weight]

theorem weight_next (x : ℚ) (le : j ≤ k) :
    weight x j (k+1) = weight x j k * x * ((k+1 : ℕ) : ℚ) / ((k+1-j : ℕ) : ℚ) := by
  have nz : ((k+1-j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : k+1-j ≠ 0)
  have hc := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq k j)
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  rw [eq_div_iff nz,weight,weight]
  rw [show k+1-j = k-j+1 by omega] at hc ⊢
  rw [pow_succ]
  linear_combination -(x^(k-j)*x) * hc

def term (v : Vector G m) (x : ℚ) (j k : ℕ) : G :=
  if h : k < m then (weight x j k * v[k].1,weight x j k * v[k].2) else (0,0)

def accum (v : Vector G m) (x : ℚ) (j i : ℕ) := ∑ k ∈ Finset.range i, term v x j k

theorem start (v : Vector G m) (x : ℚ) (j : ℕ) : accum v x j j = (0,0) := by
  apply Finset.sum_eq_zero
  intro k hk
  have h := Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)
  unfold term
  split <;> simp [weight,h]

theorem step (v : Vector G m) (x : ℚ) (j : ℕ) (i : Fin m) :
    accum v x j (i.val+1) =
      accum v x j i.val + (weight x j i.val * v[i.val].1,weight x j i.val * v[i.val].2) := by
  simp only [accum,Finset.sum_range_succ,term,dite_eq_left i.isLt]

end MatrixDiscrepancy.Gaussian.Exact.Translation
