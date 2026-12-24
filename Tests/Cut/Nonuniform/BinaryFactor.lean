import Applications.Cut.Nonuniform.Solver.Binary.Factor.Work

/-! Check digit order, a skipped pivot, reversal of the pivot blocks
and the dimensions of empty and zero factors. -/
namespace Tests.Nonuniform.BinaryFactor
open SC.Solver.Factor Cslib Cslib.LinearAlgebra

#guard squares (11/2) == [1/2,1/2,1,2]
#guard squares 0 == []
#guard squares (1/16) == [1/4]

private def singular := RowTable.ofMatrix (!![1,1,0;1,1,0;0,0,2] : Matrix (Fin 3) (Fin 3) ℚ)
#guard (compute singular).rows == [[0,0,1],[0,0,1],[1,1,0]]
#guard (compute singular).numCols == 3

private def zero (n : ℕ) := RowTable.ofMatrix (0 : Matrix (Fin n) (Fin n) ℚ)
#guard (compute (zero 0)).rows == []
#guard (compute (zero 3)).rows == [[],[],[]]
#guard (compute (zero 3)).numCols == 0

end Tests.Nonuniform.BinaryFactor
