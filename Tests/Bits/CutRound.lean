import Applications.Cut.Nonuniform.Solver.Binary.Round.Work
import Tests.Cut.Nonuniform.Rounding

/-! The first trial ties the path endpoints. The second trial separates
them, matching the rational RAM batch on the same six-bit prefix. -/
namespace CutRoundTests
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SC.Solver SC.Examples
open scoped RatTable

private def F := Factor.compute (Table.table Q)
private def bits := [true,false,true,true,true,true]
private def result (m : ℕ) (l : List Bool) :=
  Select.run (Table.table cap) (Table.table dem) (Round.scores F m l)

#guard Round.width F == 3
#guard (Round.scores F 2 bits).rows == [[0,-1/64,0],[0,1/64,1/32]]
#guard result 0 [] == [0,0,0]
#guard result 1 bits == [0,0,0]
#guard result 2 bits == [0,1,1]
#guard result 2 (bits ++ [false,true]) == result 2 bits

example : ComputableInPolyTime
    (fun a : RatTable × RatTable × RatTable × ℕ × List Bool =>
      Select.run a.1 a.2.1 (Round.scores (Factor.compute a.2.2.1) a.2.2.2.1 a.2.2.2.2))
    (encProd RatTable.enc (encProd RatTable.enc (encProd RatTable.enc (encProd encUnary encBits))))
    (encList encRat) := by
  apply Select.run_polyTime
  · polytime
  · polytime
  · exact Round.scores_polyTime (Factor.compute_polyTime.comp (by polytime))
      (by polytime) (by polytime)

end CutRoundTests
