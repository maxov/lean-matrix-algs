import Applications.Cut.Uniform.Game.Pricing
import Applications.Cut.Uniform.SparseTests.RAM.FastWork

/-! Updating the sparse weight array realizes the mathematical state's
revision, including the edge tests and all owner tests. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms SparseTests
variable {n m q k : ℕ} {T : Type} (b : Board n m (Fin q) (Fin k))
    (state : PricedState.State n m (Fin q) T)

theorem next_eq (levels : b.ls = List.finRange k) (rest : List T) (med : Vec m) :
    b.stream.next b.K (vector state) med = vector (revise b state rest med) := by
  unfold stream SparseTests.RAM.Stream.next
  rw [SparseTests.RAM.scores_eq]
  have eq := SparseTests.scores_eq (graph b.G b.edges) b.layout (clipped b) (Pricing.sketch ∘ med)
  rw [levels] at eq
  change (scores b.coordinates (capacities b.coordinates (clipped b)).1
    (clipped b) (Pricing.sketch ∘ med)).1 = _ at eq
  rw [eq]
  rfl

end UniformCut.RAM.Numerical.Board
