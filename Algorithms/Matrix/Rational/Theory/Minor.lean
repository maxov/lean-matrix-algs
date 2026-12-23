import Algorithms.Matrix.Rational.Theory.Schur
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
Border a minor by the pivot row and column. The Schur complement gives the
identity even when the remaining rows and columns are indexed differently.
-/

namespace MatrixAlgorithms.Rational
open Matrix

theorem det_extend {V I : Type} [Fintype I] [DecidableEq I]
    (Q : V → V → ℚ) (hs : ∀ x y, Q x y = Q y x) (p : V)
    (hp : Q p p ≠ 0) (r c : I → V) :
    (Matrix.of (fun i j : Unit ⊕ I =>
      Q (Sum.elim (fun _ => p) r i) (Sum.elim (fun _ => p) c j))).det =
    Q p p * (Matrix.of (fun i j => residual Q p (r i) (c j))).det := by
  let A : Matrix Unit Unit ℚ := Matrix.of fun _ _ => Q p p
  let B : Matrix Unit I ℚ := Matrix.of fun _ j => Q p (c j)
  let C : Matrix I Unit ℚ := Matrix.of fun i _ => Q (r i) p
  let D : Matrix I I ℚ := Matrix.of fun i j => Q (r i) (c j)
  let : Invertible A := {
    invOf := Matrix.of fun _ _ => (Q p p)⁻¹
    invOf_mul_self := by ext i j; simp [A, Matrix.mul_apply, hp]
    mul_invOf_self := by ext i j; simp [A, Matrix.mul_apply, hp] }
  have hblock : (Matrix.of (fun i j : Unit ⊕ I =>
      Q (Sum.elim (fun _ => p) r i) (Sum.elim (fun _ => p) c j))) =
      fromBlocks A B C D := by
    ext (i | i) (j | j) <;> rfl
  rw [hblock, det_fromBlocks₁₁, det_unique]
  refine congrArg (fun M : Matrix I I ℚ => Q p p * M.det) ?_
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, C, B, D, Matrix.of_apply,
    residual, hs p (c j), show (⅟A) () () = (Q p p)⁻¹ by rfl]
  ring

end MatrixAlgorithms.Rational
