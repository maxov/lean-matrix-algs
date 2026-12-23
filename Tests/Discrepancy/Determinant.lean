import Applications.Discrepancy.Gaussian.Determinant.Work
import Tests.Discrepancy.Rational

namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Cslib.GenericRAM MatrixDiscrepancy.Examples

#guard evaluate (0 : Table 0) == (1,0)
#guard evaluate (0 : Table 3) == (0,0)
#guard evaluate (!![(1,0),(1,0); (1,0),(0,1)] : Table 2) == (-1,1)

example : ∃ t, ExecutesSlice (M := Q) 18 (program.program 0)
    (.initList (.inl 0) (input.encode ⟨2,swapExample⟩))
    (output.encode (evaluate swapExample)) t ∧ t ≤ 215 :=
  execute swapExample (by decide)

example : ∃ t, ExecutesSlice (M := Q) 9 (program.program 0)
    (.initList (.inl 0) (input.encode ⟨0,0⟩))
    (output.encode (evaluate (0 : Table 0))) t ∧ t ≤ 17 :=
  execute (0 : Table 0) (by decide)

end MatrixDiscrepancy.Gaussian.Exact.RAM
