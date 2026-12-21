import MatrixAlgorithms.Types
import Mathlib.Data.Matrix.Mul

/-! Coordinate reductions independent of their implementations. -/
namespace MatrixAlgorithms.Vector
noncomputable section

def sumPairs (f : ℝ → ℝ → ℝ) (a : PairInput) := ∑ i, f (a.x i) (a.y i)

def squaredDistance (a : PairInput) := ∑ i, (a.x i - a.y i)^2

def weightedSquares (a : PairInput) := ∑ i, a.x i * a.y i ^ 2

theorem squaredDistance_eq (a : PairInput) :
    squaredDistance a = dotProduct (a.x - a.y) (a.x - a.y) := by
  simp [squaredDistance,dotProduct,sq]

end
end MatrixAlgorithms.Vector
