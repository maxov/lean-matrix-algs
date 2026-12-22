import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Matrix.Mul

/-! Coordinate matrices, including repeated coordinates and explicit zeros. -/
namespace MatrixAlgorithms
noncomputable section
open Matrix Finset

/-- A coordinate list. z counts stored entries (including any explicit
zeros and duplicates), so the runtime is robust to noncanonical input. -/
structure COO (m n z : ℕ) where
  row : Fin z → Fin m
  col : Fin z → Fin n
  value : Vec z

namespace COO
variable {m n z : ℕ} (A : COO m n z)

def matrix : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j =>
  ∑ l, if i = A.row l ∧ j = A.col l then A.value l else 0

theorem mul_apply (x : Vec n) (i : Fin m) :
    (A.matrix *ᵥ x) i = ∑ l, if i = A.row l then A.value l * x (A.col l) else 0 := by
  simp only [mulVec, dotProduct, matrix, of_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  by_cases h : i = A.row l <;> simp [h, ite_mul]

def swap : COO n m z := ⟨A.col, A.row, A.value⟩

theorem matrix_swap : A.swap.matrix = A.matrixᵀ := by
  ext i j
  simp [matrix, swap, and_comm]

structure Table where
  m : ℕ
  n : ℕ
  z : ℕ
  A : COO m n z

structure Input extends Table where
  x : Vec n

def result (a : Input) := List.ofFn (a.A.matrix.mulVec a.x)

/-- The list returned by the coordinate matrix-vector program. -/
abbrev mulVec := result

theorem mulVec_eq (a : Input) : mulVec a = List.ofFn (fun i =>
    ∑ j, if i = a.A.row j then a.A.value j * a.x (a.A.col j) else 0) :=
  congrArg List.ofFn (funext (a.A.mul_apply a.x))

end COO
end
end MatrixAlgorithms
