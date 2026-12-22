import Algorithms.Laplacian.Schur.Theory.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Realize the weighted graph after elimination. This dense enumeration
of ordered pairs is only a witness for equality of Laplacians. -/
namespace GraphAlgorithms.Schur
noncomputable section
open MatrixAlgorithms (Vec)
open Matrix Finset MatrixAlgorithms.SparseFactor
variable {n m : ℕ} {A : Mat n}

def pairs (n : ℕ) : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm

/-- Each unordered edge is represented by its two half-weight orientations. -/
def graph (h : Network A) : Graph n (n*n) :=
  ⟨fun e => (pairs n e).1, fun e => (pairs n e).2,
    fun e => weight A (pairs n e).1 (pairs n e).2 / 2,
    fun _ => div_nonneg (h.weight_nonneg _ _) (by norm_num)⟩

theorem adjacency (h : Network A) (i j : Fin n) : (graph h).adjacency i j = weight A i j := by
  rw [GraphAlgorithms.Graph.adjacency, of_apply, ← (pairs n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [graph, Equiv.apply_symm_apply, sum_add_distrib, mul_ite, mul_one, mul_zero]
  have sym : weight A j i = weight A i j := by
    unfold weight
    simp only [h.symm j i, eq_comm (a := j)]
  simp [sum_ite_irrel, sym]

theorem reconstruct (h : Network A) : system (graph h) (shift A) = A := by
  ext i j
  rw [system, GraphAlgorithms.Graph.lap_eq, Matrix.add_apply, Matrix.sub_apply, diagonal_apply,
    diagonal_apply, adjacency, GraphAlgorithms.Graph.degree_eq]
  simp only [adjacency, weight_sum]
  by_cases e : i = j <;> simp [weight,e]

theorem lap_of_zero_shift (h : Network A) (hz : ∀ i, shift A i = 0) :
    (graph h).lap = A := by
  have s : shift A = fun _ => 0 := funext hz
  simpa [system,s] using reconstruct h

theorem graph_after_pivot (G : Graph n m) (k : Fin n) :
    ∃ H : Graph n (n*n), H.lap = schur G.lap k :=
  let h := schur_laplacian G k
  ⟨graph h.1, lap_of_zero_shift h.1 h.2⟩

end
end GraphAlgorithms.Schur
