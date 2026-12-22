import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic

/-! The four Penrose identities characterize the real pseudoinverse
even when the matrix is rectangular or rank deficient. -/
namespace MatrixAlgorithms
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

structure IsMoorePenrose (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) : Prop where
  aba : A * B * A = A
  bab : B * A * B = B
  left : (A * B)ᵀ = A * B
  right : (B * A)ᵀ = B * A

namespace IsMoorePenrose

private theorem projections {P Q : Matrix ι ι ℝ} (p : Pᵀ = P) (q : Qᵀ = Q)
    (pq : P * Q = Q) (qp : Q * P = P) : P = Q := by
  have h := congrArg Matrix.transpose qp
  rw [transpose_mul,p,q,pq] at h
  exact h.symm

theorem unique {A : Matrix ι κ ℝ} {B C : Matrix κ ι ℝ}
    (b : IsMoorePenrose A B) (c : IsMoorePenrose A C) : B = C := by
  have l := projections b.left c.left
    (by rw [← Matrix.mul_assoc,b.aba]) (by rw [← Matrix.mul_assoc,c.aba])
  have r := projections b.right c.right
    (by
      have e : C * A * (B * A) = C * A := by rw [Matrix.mul_assoc,← Matrix.mul_assoc A,b.aba]
      have f := congrArg Matrix.transpose e
      rwa [transpose_mul,b.right,c.right] at f)
    (by
      have e : B * A * (C * A) = B * A := by rw [Matrix.mul_assoc,← Matrix.mul_assoc A,c.aba]
      have f := congrArg Matrix.transpose e
      rwa [transpose_mul,b.right,c.right] at f)
  calc
    B = B * A * B := b.bab.symm
    _ = C * A * C := by rw [r,Matrix.mul_assoc,l,← Matrix.mul_assoc]
    _ = C := c.bab

end IsMoorePenrose
end MatrixAlgorithms
