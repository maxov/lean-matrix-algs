import Algorithms.Matrix.Order.Theory.Argmin
import Algorithms.Matrix.Sparse.Theory.Entries

/-! Select one row of a sparse set system by applying its transpose to a coordinate vector. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset Matrix MatrixAlgorithms.Order
variable {I J : Type} [Fintype I] [Fintype J]

theorem dot_spike {n : ℕ} (x : Vec n) (j : Fin n) : dotProduct x (spike j) = x j := by
  simp [dotProduct,spike,mul_ite]

theorem system_spike [DecidableEq J] (S : I → Finset J) (w : I → ℝ)
    (k : Fin (Fintype.card I)) :
    (system S w).matrixᵀ *ᵥ spike k =
      flatten (fun j => if j ∈ S ((Fintype.equivFin I).symm k)
        then w ((Fintype.equivFin I).symm k) else 0) := by
  classical
  obtain ⟨i,rfl⟩ := (Fintype.equivFin I).surjective k
  have eq : spike (Fintype.equivFin I i) = flatten (fun j => if j = i then 1 else 0) := by
    funext l
    simp [spike,flatten,Equiv.symm_apply_eq]
  rw [eq,system_transpose,Equiv.symm_apply_apply]
  congr 1
  funext j
  rw [sum_eq_single i]
  · simp
  · intro a _ ne
    simp [ne]
  simp

end MatrixAlgorithms.COO
