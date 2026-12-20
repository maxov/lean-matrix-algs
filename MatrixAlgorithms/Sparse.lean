import MatrixAlgorithms.Types
import Mathlib.Data.Matrix.Mul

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

end COO
end
end MatrixAlgorithms
