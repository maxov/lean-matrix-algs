import Applications.Cut.Nonuniform.Solver.Binary.Free

/-! Orientation-independent expansion, the least qualifying seed,
no qualifying cut and vacuous input. -/
namespace Tests.Nonuniform.BinaryFree
open SC.Solver.Free Cslib Cslib.LinearAlgebra
private def weights {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) := RowTable.ofMatrix A
private def C := weights !![0,0,0,0;0,0,0,0;0,1,0,0;0,0,0,0]
private def D := weights !![0,0,0,0;0,0,0,0;0,0,0,0;0,1/2,0,0]

#guard component C 1 == [0,1,1,0]
#guard search C D == some [0,1,1,0]
#guard search C C == none
#guard search (weights (n := 0) 0) (weights (n := 0) 0) == none

end Tests.Nonuniform.BinaryFree
