import Applications.Discrepancy.Gaussian.Sampling.Work
import Tests.Discrepancy.Rational

namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Cslib.GenericRAM MatrixDiscrepancy.Examples

#guard parts (samples (0 : Table 0)) == ([1],[0])
#guard parts (samples edgeExample) == ([0,-1,0],[0,0,0])
#guard parts (samples swapExample) == ([-3,-4,-3],[-3,-3,-3])

example : ∃ t, ExecutesSlice (M := Q) 20 (program.program 46)
    (.initList (.inl 0) (input.encode ⟨2,swapExample⟩))
    (enc.encode (parts (samples swapExample))) t ∧ t ≤ 947 :=
  execute swapExample (by decide)

end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
