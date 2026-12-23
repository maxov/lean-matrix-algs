import Algorithms.Laplacian.Results.KyngSachdeva

/-! Specialize the uniform solver to inverse-square failure and ten percent error.
For a factor with a size guarantee on every run, switch to the low-degree policy. -/
namespace Examples.Laplacian
open GraphAlgorithms MatrixAlgorithms
open GraphAlgorithms.Elim.Incidence.Machine.Exact
open scoped Matrix

variable {n m : ℕ} (G : Graph n m) (connected : G.PositiveConnected) (hn : 1 < n)
include connected hn

theorem relative_error (b : Vec n) (balanced : ∑ i, b i = 0) :
    ResultBound G 2 (1/2) (solveJob G b .word 2 (1/10) (Graph.pinv connected (by omega) *ᵥ b)) :=
  (_root_.Laplacian.solve G b .word connected hn balanced (by norm_num) (by norm_num)).2

theorem every_factor_sparse (source : RAMLib.Words.Source) :
    ∀ a ∈ (LowPivot.finite G source 2 (1/4)).support,
      LowPivot.valid n m (LowPivot.sourceFor source n m 2 (1/4)).width 2 (1/4) a :=
  _root_.Laplacian.LowDegree.factor_sparse G source connected hn
    (by norm_num) (by norm_num) (by norm_num)

end Examples.Laplacian
