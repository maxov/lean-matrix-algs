import Applications.Cut.Nonuniform.Solver.Binary.Select
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Distinct and repeated thresholds, a failed trial, and ties between trials. -/
namespace Tests.Cut.Nonuniform.Select
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SC.Solver.Select
open scoped RatTable

private def allPairs : RatTable := RowTable.ofMatrix !![0,1,1;1,0,1;1,1,0]
private def edge : RatTable := RowTable.ofMatrix !![0,1/3,0;1/3,0,0;0,0,0]
private def noneDemand : RatTable := RowTable.ofMatrix (0 : Matrix (Fin 3) (Fin 3) ℚ)

#guard cost edge [1,0,1] == 2/3
#guard sweep allPairs allPairs [3,1,2] == [1,0,1]
#guard sweep allPairs allPairs [1,1,2] == [0,0,1]
#guard sweep edge allPairs [1,2,3] == [0,0,1]
#guard sweep edge noneDemand [1,2,3] == [0,0,0]
#guard run allPairs allPairs ⟨3,3,[[1,1,1],[3,1,2],[1,2,3]]⟩ == [1,0,1]
#guard run edge allPairs ⟨2,3,[[1,2,1],[1,2,3]]⟩ == [0,0,1]
#guard run edge allPairs ⟨0,3,[]⟩ == [0,0,0]
#guard run ⟨0,0,[]⟩ ⟨0,0,[]⟩ ⟨1,0,[[]]⟩ == []

example : ComputableInPolyTime (fun p : RatTable × RatTable × RatTable =>
    run p.1 p.2.1 p.2.2) (encProd RatTable.enc (encProd RatTable.enc RatTable.enc))
      (encList encRat) := by polytime

end Tests.Cut.Nonuniform.Select
