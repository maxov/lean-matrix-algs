import Applications.Discrepancy.Gaussian.Interpolation.Work
import Tests.Discrepancy.Rational

namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
open Cslib.GenericRAM MatrixDiscrepancy.Examples Sampling

#guard parts (coeffRun swapExample) == ([-3,-2,1],[-3,0,0])
#guard parts (coeffRun edgeExample) == ([0,-2,1],[0,0,0])
#guard parts (coeffRun (0 : Table 0)) == ([1],[0])

example : ∃ t, ExecutesSlice (M := Q) 22 (program.program 23)
    (.initList (.inl 0) (input.encode ⟨2,swapExample⟩))
    (enc.encode (parts (coeffRun swapExample))) t ∧ t ≤ 3008 :=
  execute swapExample (by decide)

end MatrixDiscrepancy.Gaussian.Exact.RAM.Interpolation
