import Applications.Cut.Nonuniform.Solver.Binary.Round.Tape

/-! Greedy radii include a candidate exactly eight times the previous
radius, and the cursor remains exhausted after the last radius. -/
namespace CutTapeTests
open SC.Solver.Round

example : ordered [64, 8, 0, 1, 1, 2, 7, 9, 63, 65] 12 = [1, 8, 64] := by decide +kernel
example : ordered [0, -1] 4 = [] := by decide +kernel
example : ordered [] 2 = [] := by decide +kernel
example : ordered [8, 1, 64] 1 = [1] := by decide +kernel

example : bit [true, false, false, true] 2 1 = true := rfl
example : bit [true] 2 0 = false := rfl

end CutTapeTests
