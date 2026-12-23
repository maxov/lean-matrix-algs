import Algorithms.Matrix.Separation.Theory.Oracle
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Executable checks for zero columns, repeated pivots and indefinite pairs. -/
namespace Tests.Matrix.Separation
open MatrixAlgorithms.PSD

#guard (separate (0 : Matrix (Fin 0) (Fin 0) ℚ)).isNone
#guard (separate !![0,0;0,1]).isNone
#guard (separate !![4,2;2,1]).isNone

private def entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :=
  (separate A).map List.ofFn

#guard entries !![1,2;2,1] == some [-2,1]
#guard entries !![0,-2;-2,3] == some [-4,-4]

-- The first elimination leaves a zero diagonal and a nonzero off-diagonal.
-- Lift both coordinates of this indefinite pair through the previous pivot.
#guard entries !![4,2,2;2,1,3;2,3,1] == some [-3/2,-1,4]

end Tests.Matrix.Separation
