module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Log

/-! Compute the positive bit width of a rounded nonnegative quantity
by comparing field values with successive powers of two. -/
public section
namespace RAMLib
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

theorem log2_succ_eq_clog (n : ℕ) :
    n.log2+1 = Nat.clog 2 (max (n+1) 2) := by
  apply le_antisymm
  · rw [Nat.succ_le_iff,Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
    by_cases empty : n = 0
    · rw [empty]; decide
    exact lt_of_le_of_lt ((Nat.le_log2 empty).mp le_rfl)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..))
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  exact max_le Nat.lt_log2_self (by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos n.log2))

theorem bitWidth_eq_clog {x : K} (h : 0 ≤ x) :
    ⌈x⌉₊.log2+1 = Nat.clog 2 ⌈max (x+1) 2⌉₊ := by
  have eq : ⌈max (x+1) 2⌉₊ = max (⌈x⌉₊+1) 2 := by
    rcases le_total (x+1) 2 with le|le
    · have l := Nat.ceil_mono le
      rw [Nat.ceil_add_one h,Nat.ceil_ofNat] at l
      rw [max_eq_right le,max_eq_right l,Nat.ceil_ofNat]
    have l := Nat.ceil_mono le
    rw [Nat.ceil_add_one h,Nat.ceil_ofNat] at l
    rw [max_eq_left le,max_eq_left l,Nat.ceil_add_one h]
  rw [eq,log2_succ_eq_clog]

end RAMLib
