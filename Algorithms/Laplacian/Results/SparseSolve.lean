import Algorithms.Laplacian.Results.Solver
import Algorithms.Laplacian.Results.SparseMatrix

/-! Uniform solve on symmetric COO input. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open GraphAlgorithms.Schur Matrix
variable {q : ℕ} {A : Mat n}

/-- The matrix encoding of a connected multigraph uses the total
conductance in either orientation. It gives the same linear system. -/
theorem sparse12 (G : Graph n m) (b : Vec n) (conn : G.PositiveConnected) (hn : 1 < n)
    (sum : ∑ i, b i = 0) (ep : 0 < ε) (e : Fin q ≃ ↥(Sparse.upper G.lap))
    (kind : Words.Source) :
    let H := Sparse.graph G.lap e
    let B := Graph.pinv conn (by omega)
    let j := solveJob H b kind 2 ε (B *ᵥ b)
    H.lap = G.lap ∧ ResultBound H 2 (1/2) j ∧
    (j.peak q 2 (1/2):ℝ) ≤ 76800000000*loadFactor j.src (precision ε)*cubicWork G.lap := by
  let H := Sparse.graph G.lap e
  have c := Sparse.connected G conn e
  have eq : H.lap = G.lap := Sparse.compressed G e
  obtain ⟨inv,bound⟩ := theorem12 H b kind c hn sum (by norm_num : (1:ℝ) < 2) ep
  have same : Graph.pinv c (by omega) = Graph.pinv conn (by omega) :=
    inv.unique (by rw [eq]; exact Graph.pinv_spec conn _)
  rw [same] at bound
  refine ⟨eq,bound,bound.rates.peak.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (fixed_le e) (by positivity)).trans (le_of_eq (by simp only [H,solveJob]; ring))

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact
