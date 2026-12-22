import Algorithms.Laplacian.Results.Complexity
import Algorithms.Laplacian.Results.Iteration
import Algorithms.Laplacian.Results.LowDegree
import Algorithms.Laplacian.Results.SparseFactor

/-! Descriptive entry points for the online solver and the two factorization policies.
The underlying declarations retain the numbering of Kyng and Sachdeva. -/

namespace Laplacian
open GraphAlgorithms.Elim.Incidence.Machine.Exact

/-- Theorem 3.1 with tunable accuracy and confidence. -/
alias factor_approx := theorem31
/-- Theorem 1.1 at half accuracy and inverse-square failure probability. -/
alias factor_sparse := theorem11
/-- Theorem 1.2, measured relative to the Moore–Penrose solution. -/
alias solve := theorem12
/-- The centered output agrees with the paper's preconditioned iteration. -/
alias solve_iteration := iteration12
/-- Time and random-source charges for the uniform solver. -/
alias solve_cost := solver_cost

namespace LowDegree

/-- Appendix B.1 with a pathwise bound on the size of the factor. -/
alias factor_approx := theoremB1

/-- Every output of the bounded low-degree driver satisfies the size bound,
including the fallback on expiration. -/
theorem factor_sparse {n m : ℕ} (G : GraphAlgorithms.Graph n m) (kind : RAMLib.Words.Source)
    (conn : G.PositiveConnected) (hn : 1 < n)
    {δ η : ℝ} (hd : 1 < δ) (he : 0 < η) (half : η ≤ 1/2) :
    ∀ a ∈ (LowPivot.finite G kind δ η).support,
      LowPivot.valid n m (LowPivot.sourceFor kind n m δ η).width δ η a :=
  (factor_approx G kind conn hn hd he half).always

end LowDegree
end Laplacian
