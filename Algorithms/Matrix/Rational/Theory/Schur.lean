import Mathlib.Algebra.Field.Rat

/-! Symmetric Schur updates shared by rational factorization and separation.
When a pivot is zero the update is the identity. -/
namespace MatrixAlgorithms.Rational
variable {V : Type}

def residual (Q : V → V → ℚ) (p x y : V) :=
  Q x y - Q x p * Q y p / Q p p

theorem residual_zero {Q : V → V → ℚ} {p : V} (h : Q p p = 0) : residual Q p = Q := by
  funext x y
  simp [residual,h]

theorem residual_symm {Q : V → V → ℚ} (hs : ∀ x y, Q x y = Q y x) (p x y : V) :
    residual Q p x y = residual Q p y x := by
  rw [residual,residual,hs x y,mul_comm]

end MatrixAlgorithms.Rational
