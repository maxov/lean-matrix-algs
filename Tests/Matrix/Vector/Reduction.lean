import Algorithms.Matrix.Vector.Reduction

open MatrixAlgorithms Cslib.GenericRAM.Algebraic

-- Choose a built-in summand or compile a new one.
example : RealComputableInO Vector.squaredDistance (· + 1) Vector.PairInput.n :=
  Vector.differenceSquared.sum_work

private noncomputable def loss : Scalar (fun x y => (x-y)^2 * y^2) := by compile_scalar

example : RealComputableInO (Vector.sumPairs (fun x y => (x-y)^2 * y^2))
    (· + 1) Vector.PairInput.n := loss.sum_work

-- The budget includes setup, the output write and halt.
example (n : ℕ) : loss.steps n = 12*n+11 := rfl
