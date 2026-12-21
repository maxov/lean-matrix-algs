import MatrixAlgorithms.PairReduction

/-!
# Three reductions from scalar expressions

To add a reduction, write its summand as a two-argument function. Use
`compile_scalar` to obtain the implementation. The three projections
`sum_call`, `sum_run` and `sum_work` expose the subroutine, the assembled
program and the asymptotic theorem.
-/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM.Algebraic
noncomputable section

def product : Scalar (fun x y => x*y) := by compile_scalar
def differenceSquared : Scalar (fun x y => (x-y)^2) := by compile_scalar
def weightedSquare : Scalar (fun w x => w*x^2) := by compile_scalar

theorem inner_work : RealComputableInO inner (· + 1) PairInput.n :=
  product.sum_work

theorem squaredDistance_work : RealComputableInO squaredDistance (· + 1) PairInput.n :=
  differenceSquared.sum_work

theorem weightedSquares_work : RealComputableInO weightedSquares (· + 1) PairInput.n :=
  weightedSquare.sum_work

theorem product_steps (n : ℕ) : product.steps n = 9*n+11 := rfl
theorem squaredDistance_steps (n : ℕ) : differenceSquared.steps n = 10*n+11 := rfl
theorem weightedSquares_steps (n : ℕ) : weightedSquare.steps n = 10*n+11 := rfl

end
end MatrixAlgorithms.Vector
