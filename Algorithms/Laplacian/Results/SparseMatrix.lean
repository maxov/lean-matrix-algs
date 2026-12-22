import Algorithms.Laplacian.Schur.Theory.Sparse
import Algorithms.Laplacian.Execution.Result

/-! Relate the sparse COO input length to the number of nonzero matrix entries. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open GraphAlgorithms.Schur Matrix
variable {q : ℕ} {A : Mat n}

def cubicWork (A : Mat n) : ℝ := nnz A * (1+(Nat.clog 2 n:ℝ))^3

theorem fixed_le (e : Fin q ≃ ↥(Sparse.upper A)) :
    leading n q 2 (1/2) ≤ 16*cubicWork A := by
  unfold leading cubicWork
  rw [show ((2:ℝ)/(1/2))^2 = 16 by norm_num,← mul_assoc]
  gcongr
  exact Sparse.records e

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
