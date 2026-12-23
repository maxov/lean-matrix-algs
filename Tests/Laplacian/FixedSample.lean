import Algorithms.Laplacian.Sparsification.Width

/-! No matrix, spectral comparison, scores, sign table or random seed is
supplied to the program. The clock and width cover the entire request. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Checks
open Machine RAMLib

/-- One fixed instruction list for arbitrary connected support, parallel
edges and loops. A quarter relative error costs at most one percent risk. -/
example : ∃ (r : ℕ) (code : Online.Flat.Program r) (D i literals : ℕ),
    ∀ {n m : ℕ} (G : Graph n m), G.PositiveConnected → 1 < n →
      let d : Dimensions := ⟨n,m,700,4⟩
      Correct code (Parameters.width d.size D) (Resistance.Request.Driver.cachedTime d i literals (d.fuel (spread G)) 15)
        G 700 4 (1/4) ∧ Budget code (Parameters.width d.size D) (request G 700 4) d.coins := by
  obtain ⟨r,code,D,i,literals,ok⟩ := verified
  refine ⟨r,code,D,i,literals,?_⟩
  intro n m G conn hn
  exact ok G _ conn hn (by decide) (by norm_num) (by norm_num) (by norm_num)

example {n m : ℕ} (G : Graph n m) (K Y : ℕ) :
    (request G K Y).length = 3*m+6 := by
  rw [request,List.length_append,Resistance.graph_length]
  simp only [MatrixAlgorithms.COO.width,MatrixAlgorithms.COO.height,MatrixAlgorithms.COO.weights,
    MatrixAlgorithms.COO.columns,List.length_cons,List.length_nil]
  omega

end GraphAlgorithms.Graph.Sparsification.Checks
