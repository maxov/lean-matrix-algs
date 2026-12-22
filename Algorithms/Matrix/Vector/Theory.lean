import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Matrix.Mul

/-! Vector operations on a shared dimension. See `Algorithms.Matrix.Vector.Reduction` for programs. -/
namespace MatrixAlgorithms.Vector
noncomputable section

structure ScaleInput where
  n : ℕ
  x : Vec n
  c : ℝ

def sum (a : PairInput) := List.ofFn (a.x + a.y)
def diagonal (a : PairInput) := List.ofFn ((Matrix.diagonal a.x).mulVec a.y)
def scaled (a : ScaleInput) := List.ofFn (a.c • a.x)
def twice (a : PairInput) := List.ofFn (fun i => a.x i + 2 * a.y i)
def squaredSum (a : PairInput) := dotProduct (a.x+a.y) (a.x+a.y)
def squaredNorm (v : List ℝ) := dotProduct v.get v.get

theorem squaredNorm_eq (v : List ℝ) : squaredNorm v = ∑ i, (v.get i)^2 := by
  simp [squaredNorm,dotProduct,pow_two]

def reciprocals (x : List ℝ) := x.map (fun v => 1 / v)

def normalized {n : ℕ} (x : Vec n) : Vec n := fun i => x i / ∑ j, x j

def inner (a : PairInput) := dotProduct a.x a.y

def pointwise (f : ℝ → ℝ → ℝ) (a : PairInput) := List.ofFn fun i => f (a.x i) (a.y i)

def intermediate (a : PairInput) : PairInput := ⟨a.n,a.x+a.y,a.y⟩

def sumPairs (f : ℝ → ℝ → ℝ) (a : PairInput) := ∑ i, f (a.x i) (a.y i)

def squaredDistance (a : PairInput) := ∑ i, (a.x i - a.y i)^2

def weightedSquares (a : PairInput) := ∑ i, a.x i * a.y i ^ 2

theorem inner_eq_sumPairs (a : PairInput) : inner a = sumPairs (· * ·) a := rfl

theorem squaredDistance_nonneg (a : PairInput) : 0 ≤ squaredDistance a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem squaredDistance_eq (a : PairInput) :
    squaredDistance a = dotProduct (a.x - a.y) (a.x - a.y) := by
  simp [squaredDistance,dotProduct,sq]

end
end MatrixAlgorithms.Vector

namespace MatrixAlgorithms.Pipeline
open MatrixAlgorithms.Vector

/-- A pointwise pass replaces the left operand and retains the right one. -/
noncomputable def replace (f : ℝ → ℝ → ℝ) (a : PairInput) : PairInput :=
  ⟨a.n,fun i => f (a.x i) (a.y i),a.y⟩

end MatrixAlgorithms.Pipeline
