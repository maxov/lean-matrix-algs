module

public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log

/-! Numerical bounds for divide-and-conquer costs and word sizes. -/
public section
namespace RAMLib
open Finset

/-- Bound a recurrence by checking one level and strict size decrease.
Different children may have the same size. -/
theorem divide_bound {ι : Type*} (time bound work : ℕ → ℕ) (children : ℕ → Finset ι)
    (size : ℕ → ι → ℕ) (smaller : ∀ n i, i ∈ children n → size n i < n)
    (recurrence : ∀ n, time n ≤ work n + ∑ i ∈ children n, time (size n i))
    (majorant : ∀ n, work n + ∑ i ∈ children n, bound (size n i) ≤ bound n)
    (n : ℕ) : time n ≤ bound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact (recurrence n).trans ((Nat.add_le_add_left
      (sum_le_sum fun i hi => ih _ (smaller n i hi)) _).trans (majorant n))

/-- Width for a scaled polynomial allocation, including size zero. -/
theorem wordWidth (D n d B : ℕ) (bound : B+1 ≤ (n+1)^d) :
    D*(B+1) < 2^(Nat.clog 2 (D+1) + d*Nat.clog 2 (n+1)) := by
  rw [pow_add,mul_comm d,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le'
    (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _))
    (bound.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)) (Nat.succ_pos _)

theorem fits_scaled {D n d B w : ℕ} (bound : B+1 ≤ (n+1)^d)
    (wide : Cslib.WordRAM.logWidth (Nat.clog 2 (D+1)+d) n ≤ w) :
    D*(B+1) < 2^w := by
  apply (wordWidth D n d B bound).trans_le
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ wide
  rw [Cslib.WordRAM.logWidth,Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)))

/-- Reserve b bits for a constant factor and d factors of the input
size. Equality is intentional when the allocation fills the address space. -/
theorem word_capacity {k n w : ℕ} (width : Cslib.WordRAM.logWidth k n ≤ w)
    (b d : ℕ) (room : b+d ≤ k) : 2^b * (n+1)^d ≤ 2^w := by
  have size : (n+1)^d ≤ 2^Cslib.WordRAM.logWidth d n :=
    le_of_not_gt fun bad => (lt_irrefl _) (Cslib.WordRAM.fits_of_lt_pow bad)
  refine (Nat.mul_le_mul_left (2^b) size).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ ((Cslib.WordRAM.logWidth_mono room le_rfl).trans width)
  rw [Cslib.WordRAM.logWidth,Cslib.WordRAM.logWidth,add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

theorem size_fits {k n w : ℕ} (width : Cslib.WordRAM.logWidth k n ≤ w) (pos : 0 < k) :
    n < 2^w :=
  (Cslib.WordRAM.fits_of_lt_pow (Nat.le_self_pow pos.ne' (n+1) : n < (n+1)^k)).mono width

end RAMLib
