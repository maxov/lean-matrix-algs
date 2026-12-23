import Algorithms.Laplacian.Sparsification.Width

/-! No matrix, spectral comparison, scores, sign table or random seed is
supplied to the program. The clock and width cover the entire request. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Checks
open Machine RAMLib

/-- One fixed instruction list for arbitrary connected support, parallel
edges and loops. A quarter relative error costs at most one percent risk. -/
example : ∃ (r : ℕ) (code : Online.Flat.Program r) (D i : ℕ),
    ∀ {n m : ℕ} (G : Graph n m), G.PositiveConnected → 1 < n →
      let d : Dimensions := ⟨n,m,700,4⟩
      Correct code (Parameters.width (d.scale (spread G)) D) (Driver.clock d i (spread G))
        G 700 4 (1/4) := by
  obtain ⟨r,code,D,i,ok⟩ := verified
  refine ⟨r,code,D,i,?_⟩
  intro n m G conn hn
  exact ok G _ conn hn (by decide) (by norm_num) (by norm_num) (by norm_num)

example {n m : ℕ} (G : Graph n m) (K Y : ℕ) :
    (request G K Y).length = 3*m+6 := by
  rw [request,List.length_append,Resistance.graph_length]
  simp only [MatrixAlgorithms.COO.width,MatrixAlgorithms.COO.height,MatrixAlgorithms.COO.weights,
    MatrixAlgorithms.COO.columns,List.length_cons,List.length_nil]
  omega

end GraphAlgorithms.Graph.Sparsification.Checks
