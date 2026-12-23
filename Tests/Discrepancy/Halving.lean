import Applications.Discrepancy.Rounding.Halving.Work

namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM

private def exampleInput : Request :=
  (18,10,[[],[(false,10),(true,9),(true,0)],[(false,0)]])

#guard report exampleInput == ⟨(3,2),2,2⟩
#guard report (1,1,[[(false,1-1/8000),(false,0)]]) == ⟨(2,1),1,1⟩
#guard report (2,5,[[(false,5)],[],[(true,5)]]) == ⟨(5,0),3,2⟩
#guard report (0,0,[]) == ⟨(2,0),0,0⟩

example : ∃ t, ExecutesSlice (M := Q) 49 (program.program 0)
    (.initList (.inl 0) (input.encode exampleInput))
    (output.encode (3,2)) t ∧ t ≤ 75 := by
  have h : report exampleInput = ⟨(3,2),2,2⟩ := by decide +kernel
  simpa only [h,show time ⟨(3,2),2,2⟩ = 75 by decide] using
    execute exampleInput (w := 49) (by decide)

end MatrixDiscrepancy.StepCount.Halving
