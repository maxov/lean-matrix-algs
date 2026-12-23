import Applications.Cut.Nonuniform.Elimination.Theory.Eliminate

/-!
Dimension of the rational Gram factor in terms of the pivot sizes encountered
during elimination. No bound on growth of those pivots is assumed.
-/

open Finset
namespace SC
variable {V : Type}

/-- Base-four digit count used for the reciprocal of a nonzero pivot. -/
def pivotDigits (a : ℚ) : ℕ :=
  let q := a⁻¹
  Nat.log 4 (q.num.natAbs * q.den) + 1

/-- Maximum digit count along the actual elimination order. Skipped pivots
contribute no coordinates and do not modify the residual. -/
def maxPivotDigits : List V → (V → V → ℚ) → ℕ
  | [], _ => 0
  | p :: rows, Q =>
    if Q p p = 0 then maxPivotDigits rows Q
    else max (pivotDigits (Q p p)) (maxPivotDigits rows (residual Q p))

namespace Eliminate

private theorem pivot_size (a : ℚ) :
    (squareVector a⁻¹).1 ≤ 3 * pivotDigits a :=
  (digitVector_correct _ _ (Nat.lt_pow_succ_log_self (b := 4) (by decide)
    (a⁻¹.num.natAbs * a⁻¹.den))).1

theorem eliminate_size [DecidableEq V] (vertices rows : List V) (Q : V → V → ℚ) :
    (eliminate vertices rows Q).1 ≤ 3 * rows.length * maxPivotDigits rows Q := by
  induction rows generalizing Q with
  | nil => simp [eliminate]
  | cons p rows ih =>
    by_cases h : Q p p = 0
    · rw [eliminate, maxPivotDigits, List.length_cons]
      simp only [ite_eq_left h]
      exact (ih Q).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.le_succ _)))
    · have heq : (eliminate vertices (p :: rows) Q).1 =
          (eliminate vertices rows (residual Q p)).1 + (squareVector (Q p p)⁻¹).1 := by
        simp only [eliminate, ite_eq_right h, column_map]
        rfl
      rw [heq, maxPivotDigits, ite_eq_right h, List.length_cons]
      let B := max (pivotDigits (Q p p)) (maxPivotDigits rows (residual Q p))
      calc
        _ ≤ 3 * rows.length * B + 3 * B := by
          exact Nat.add_le_add
            ((ih _).trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
            ((pivot_size _).trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        _ = 3 * (rows.length + 1) * B := by ring

end Eliminate

theorem factorList_size [DecidableEq V] (vertices : List V) (Q : V → V → ℚ) :
    (factorList vertices Q).1 ≤ 3 * vertices.length * maxPivotDigits vertices Q :=
  Eliminate.eliminate_size vertices vertices Q

/-- At most three coordinates per digit for each of the at most `|V|`
nonzero pivots. The estimate also holds for matrices without a PSD hypothesis. -/
theorem factor_size [Fintype V] [LinearOrder V] (Q : V → V → ℚ) :
    (factor Q).1 ≤ 3 * Fintype.card V * maxPivotDigits (univ.sort (· ≤ ·)) Q := by
  simpa only [factor, length_sort, card_univ] using factorList_size (univ.sort (· ≤ ·)) Q

end SC
