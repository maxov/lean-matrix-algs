import Applications.Cut.Nonuniform.Elimination.Theory.Clear
import Applications.Cut.Nonuniform.Elimination.Theory.DetBound
import Applications.Cut.Nonuniform.Elimination.Theory.Minor
import Algorithms.Matrix.Rational.Theory.Growth

namespace SC
open Finset
export MatrixAlgorithms.Rational (Controlled minorBits controlled_start)
variable {V : Type} {Q : V → V → ℚ} {k m : ℕ}

theorem Controlled.pivot (h : Controlled Q m k) (p : V) (hp : Q p p ≠ 0) :
    pivotDigits (Q p p) ≤ 2*k+1 := by
  have he := h.entry p p
  refine digits_of_small ⟨?_, ?_⟩
  · rw [← Rat.den_inv_of_ne_zero (inv_ne_zero hp), inv_inv]
    exact he.2
  · rw [Rat.den_inv_of_ne_zero hp]
    exact he.1

theorem pivot_growth (rows : List V) (h : Controlled Q rows.length k)
    (hs : ∀ x y, Q x y = Q y x) : maxPivotDigits rows Q ≤ 2*k+1 := by
  induction rows generalizing Q with
  | nil => simp [maxPivotDigits]
  | cons p rows ih =>
    rw [maxPivotDigits]
    split
    · exact ih h.skip hs
    · rename_i hp
      refine max_le (Controlled.pivot h p hp) (ih (h.step hs p hp) ?_)
      intro x y
      simp only [residual, hs x y, mul_comm (Q x p) (Q y p)]

/-- The number of rational coordinates is polynomial in input size. -/
theorem factor_polynomial [Fintype V] [LinearOrder V] (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x) (b : ℕ) (h : ∀ i j, Small (Q i j) (2^b)) :
    (factor Q).1 ≤ 3 * Fintype.card V * (2 * minorBits (Fintype.card V) b + 1) := by
  refine (factor_size Q).trans (Nat.mul_le_mul_left _ (pivot_growth _ ?_ hs))
  simpa only [length_sort, card_univ] using controlled_start Q b h

end SC
