import Algorithms.Matrix.RowMajor.Theory
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inversion and linear systems

`invert`, `solution` and `Batch.solutions` use Mathlib's total inverse.
A unit determinant makes the returned vector or matrix a solution.
For the elimination proof import `Algorithms.Matrix.Elimination.Theory.GaussJordan`.
-/
namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense
open scoped Matrix
noncomputable section

def success {n : ℕ} (A : Mat n n) : ℝ := if A.det = 0 then 0 else 1

def invert {K : Type} [Field K] [DecidableEq K] (a : Square K) : Square K := ⟨a.n,a.A⁻¹⟩

structure RHS (K : Type := ℝ) extends Square K where
  b : Fin n → K

def solution {K : Type} [Field K] [DecidableEq K] (a : RHS K) : List K :=
  List.ofFn (a.A⁻¹ *ᵥ a.b)

namespace Batch
structure Systems extends Square where
  k : ℕ
  B : Mat n k

def Systems.product (a : Systems) : Product := ⟨a.toSquare.table,a.k,a.B⟩
def prepared (a : Systems) : Product := ⟨(invert a.toSquare).table,a.k,a.B⟩
def solutions (a : Systems) := mul (prepared a)

theorem solves (a : Systems) (ok : IsUnit a.A.det) : a.A * (a.A⁻¹ * a.B) = a.B := by
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ok,Matrix.one_mul]

end Batch
end
end MatrixAlgorithms.Elimination
