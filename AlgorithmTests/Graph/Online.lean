import AlgorithmTests.Graph.Laplacian
import GraphAlgorithms.Sampled.Online.Complexity

/-! End-to-end regression clients. The two parallel conductances on
the first edge add to one. The solution is already centered. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Checks
open RAMLib MatrixAlgorithms Laplacian.Checks Matrix
noncomputable section

theorem quarter (kind : Words.Source) : Factorization chain kind (3/2) (1/4) :=
  theorem31 chain kind connected (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem chain_query (kind : Words.Source) :
    ResultBound chain 2 (1/2) (iterationJob chain ![1,0,-1] kind 2 (1/10) ![1,0,-1]) := by
  have sum : ∑ i : Fin 3, (![1,0,-1] : Vec 3) i = 0 := by norm_num [Fin.sum_univ_three]
  have eq : Graph.pinv connected (by decide) *ᵥ ![1,0,-1] = ![1,0,-1] :=
    (connected.centered (by decide) sum).unique
      (Graph.pinv_solution connected (by decide) sum) ⟨centered,sum⟩
  have h := iteration12 chain ![1,0,-1] kind connected (by decide) sum
    (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 1/10)
  rwa [eq] at h

theorem finite_bits :
    let j := iterationJob chain ![1,0,-1] .bit 2 (1/10) ![1,0,-1]
    (∀ a ∈ (j.finite 3 2 (1/2)).support, j.valid a) ∧
    (j.finite 3 2 (1/2)).expectReal j.bad ≤ 1/9 := by
  exact ⟨(chain_query .bit).always,(chain_query .bit).boundedFailure.trans (by norm_num)⟩

theorem parallel_matrix :
    let e := (Schur.Sparse.upper chain.lap).equivFin.symm
    (Schur.Sparse.graph chain.lap e).lap = chain.lap ∧
      (Schur.Sparse.graph chain.lap e).PositiveConnected :=
  ⟨Schur.Sparse.compressed chain _,Schur.Sparse.connected chain connected _⟩

theorem source_cost (n m : ℕ) (δ η ε : ℝ) :
    (Setup.device .word n m δ η ε).calls = 1 ∧
    (Setup.device .bit n m δ η ε).calls = Setup.bits n m δ η :=
  ⟨rfl,rfl⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Checks
