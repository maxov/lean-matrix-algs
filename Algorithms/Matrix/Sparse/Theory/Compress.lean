import Algorithms.Matrix.Sparse.MulVec.Theory
import Algorithms.Matrix.Indexed.Theory.Select

/-! Drop explicit zeros from a coordinate list. A repeated coordinate
may have many nonzero contributions, including ones that cancel. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset Indexed.Select
variable {m n z k : ℕ} (A : COO m n z) {j : Fin k → Fin z}

def retain (j : Fin k → Fin z) : COO m n k :=
  ⟨A.row ∘ j, A.col ∘ j, A.value ∘ j⟩

theorem retain_matrix (inj : Function.Injective j)
    (cover : ∀ i, A.value i ≠ 0 → ∃ r, j r = i) : (A.retain j).matrix = A.matrix := by
  ext a b
  simp only [matrix,Matrix.of_apply]
  refine sum_of_injOn j inj.injOn (fun _ _ => mem_univ _) ?_ (fun _ _ => rfl)
  intro i _ absent
  have zero : A.value i = 0 := by
    by_contra nz
    obtain ⟨r,rfl⟩ := cover _ nz
    exact absent ⟨r,mem_univ _,rfl⟩
  simp [zero]

theorem compress_matrix (h : Selection A.value j) : (A.retain j).matrix = A.matrix :=
  A.retain_matrix h.injective (fun i => (h.mem i).mpr)

end MatrixAlgorithms.COO
