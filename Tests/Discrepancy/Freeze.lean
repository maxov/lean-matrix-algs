import Applications.Discrepancy.Rounding.Freeze.Trial

namespace MatrixDiscrepancy.Algorithm.Near
open Cslib.GenericRAM
open Gaussian.Exact.RAM (Q)

#guard find 2 [3/4,-1,1] == (1,-1)
#guard find 2 [3/4,-3/4] == (2,0)
#guard find 2 [1,-1] == (0,1)
#guard find 4 [] == (0,0)

example : ∃ t, ExecutesSlice (M := Q) 21 (program.program 0)
    (.initList (.inl 0) (input.encode (2,[3/4,-1,1])))
    (output.encode (1,-1)) t ∧ t ≤ 56 := by
  have res : find 2 [3/4,-1,1] = (1,-1) := by decide +kernel
  have len : inspected 2 [3/4,-1,1] = 2 := by decide +kernel
  simpa only [res,len] using execute 2 [3/4,-1,1] (w := 21) (by decide)

end MatrixDiscrepancy.Algorithm.Near
