import Algorithms.Matrix.Vector.Theory
import Algorithms.Matrix.Sparse.MulVec
import Algorithms.Matrix.Dense.MulVec

/-! Older declaration names remain available after updating imports. -/
open MatrixAlgorithms

example (a : Vector.PairInput) : Vector.inner a = dotProduct a.x a.y := rfl
example (a : COO.Input) : COO.mulVec a = COO.result a := rfl
example (a : Dense.Input) : Dense.mulVec a = Dense.result a := rfl

-- The legacy equalities remain definitional even where the underlying
-- arithmetic is now shared with another operation.
example (a : Vector.PairInput) : Vector.weightedSquares a = ∑ i, a.x i * a.y i ^ 2 := rfl

set_option linter.deprecated false in
example : Cslib.GenericRAM.Algebraic.RealComputableInO COO.result (· + 1) COO.extent :=
  COO.mv_work
