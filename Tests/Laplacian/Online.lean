import Algorithms.Laplacian.Results.SparseFactor
import Algorithms.Laplacian.Results.Iteration
import Tests.Laplacian.Laplacian
import Algorithms.Laplacian.Results.Complexity
import Algorithms.Laplacian.Results.LowDegree

/-! End-to-end regression clients. The two parallel conductances on
the first edge add to one. The solution is already centered. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Checks
open RAMLib MatrixAlgorithms Laplacian.Checks Matrix
noncomputable section

theorem quarter (kind : Words.Source) : Factorization chain kind (3/2) (1/4) :=
  theorem31 chain kind connected (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem low_degree (kind : Words.Source) : LowPivot.Result chain kind (3/2) (1/4) :=
  theoremB1 chain kind connected (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem low_joint :
    (LowPivot.run chain .word 2 (1/2) (LowPivot.time .word 3 3 2 (1/2))).expectReal
      (fun z => z.result.elim 1
        (LowPivot.bad chain (1/2) (LowPivot.sourceFor .word 3 3 2 (1/2)).width)) ≤ 1/9 := by
  have h := theoremB1 chain .word connected (by decide) (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 1/2) le_rfl
  exact h.joint.trans (by norm_num)

private def hub (i : Fin 5) : Edge 5 := ⟨0,i,1,one_pos⟩

/-- With five active vertices the hub is rejected. With four it is
exactly at twice the mean and must pass. Loops never inflate a degree. -/
theorem pivot_threshold :
    0 ∉ Low.eligible Finset.univ (Elim.initial [hub 1,hub 2,hub 3,hub 4]) ∧
    1 ∈ Low.eligible Finset.univ (Elim.initial [hub 1,hub 2,hub 3,hub 4]) ∧
    0 ∈ Low.eligible {0,1,2,3} (Elim.initial [hub 1,hub 2,hub 3,hub 0]) ∧
    0 ∈ Low.eligible {0} (Elim.initial [hub 0]) := by
  decide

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
