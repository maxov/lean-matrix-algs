import Algorithms.Matrix.Rational.Theory.Height
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
Clearing a rational matrix with a common denominator. The product ranges
over all ordered pairs and equals one for the empty matrix.
-/

open Finset
namespace MatrixAlgorithms.Rational

/-- Bounds on the common denominator and the resulting integer entries. -/
theorem clear_entries {V : Type} [Fintype V] (Q : V → V → ℚ) (b : ℕ)
    (h : ∀ i j, Small (Q i j) (2^b)) :
    ∃ (D : ℕ) (A : V → V → ℤ), 0 < D ∧ D ≤ 2^(b*(Fintype.card V * Fintype.card V)) ∧
      (∀ i j, (A i j : ℚ) = D * Q i j) ∧
      (∀ i j, (A i j).natAbs ≤ 2^(b*(Fintype.card V * Fintype.card V) + b)) := by
  let den := fun p : V × V => (Q p.1 p.2).den
  let D := ∏ p, den p
  have hD : D ≤ 2^(b*(Fintype.card V * Fintype.card V)) := by
    calc
      D ≤ ∏ _p : V × V, (2 : ℕ)^b :=
        prod_le_prod (fun p _ => (h p.1 p.2).2)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_prod, ← pow_mul]
  refine ⟨D, fun i j => ((D / (Q i j).den : ℕ) : ℤ) * (Q i j).num,
    prod_pos (fun p _ => (Q p.1 p.2).den_pos), hD, ?_, ?_⟩
  · intro i j
    have hd : (Q i j).den ∣ D := dvd_prod_of_mem den (mem_univ (i, j))
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc,
      ← Nat.cast_mul, Nat.div_mul_cancel hd]
  · intro i j
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans hD) (h i j).1

end MatrixAlgorithms.Rational
