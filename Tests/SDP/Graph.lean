import Applications.SDP.Binary.Work

/-! Objective coefficients, readout and zero-dimensional runs of the graph SDPs. -/
namespace Tests.SDP.Graph
open Cslib Cslib.LinearAlgebra MatrixAlgorithms.SDP GraphBinary

private def signed : Block 2 ℚ := !![5,1;-3,0]
private def table := RowTable.ofMatrix signed

#guard MaxCut.cut signed {0} == -2
#guard MaxCut.cut signed ∅ == 0
#guard score true table == [0,1/2,1/2,0]
#guard score false table == [1,0,0,1]
#guard score false (RowTable.ofMatrix (1 : Block 2 ℚ)) == [1,1,1,1]
#guard (core true table).length == 9
#guard (thetaBlocks table).length == 10

#guard (matrix true table [3,1,5,7]).rows == [[1,3],[3,1]]
#guard (matrix false table [3,1,5,7]).rows == [[3,0],[0,7]]
#guard (fill (matrix false table [0,0,0,0])).rows == [[1/2,0],[0,1/2]]
#guard (MaxCut.solve (0 : Block 0 ℚ) (1/10)).isSome
#guard (Theta.solve (0 : Block 0 ℚ) (1/10)).isSome

example : ∃ Q, MaxCut.solve signed (1/10) = some Q ∧
    MaxCut.Feasible (Q.map (Rat.castHom ℝ)) ∧
    ∀ S, (MaxCut.cut signed S:ℝ) ≤ MaxCut.value signed (Q.map (Rat.castHom ℝ)) + 1/10 := by
  simpa using MaxCut.upper_certificate signed (show (0:ℚ) < 1/10 by norm_num)

example : ∃ Q, Theta.solve signed (1/10) = some Q ∧
    Theta.Feasible signed (Q.map (Rat.castHom ℝ)) ∧
    ∀ S, Theta.Independent signed S → (S.card:ℝ) ≤ Theta.value (Q.map (Rat.castHom ℝ)) + 1/10 := by
  simpa using Theta.upper_certificate signed (show (0:ℚ) < 1/10 by norm_num)

end Tests.SDP.Graph
