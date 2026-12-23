import Applications.Discrepancy.Gaussian.Taylor.Work
import Tests.Discrepancy.Rational

namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Examples MatrixDiscrepancy.Gaussian.Exact.Translation Cslib.GenericRAM

#guard check (coeffRun edgeExample) 2
#guard !(check (coeffRun edgeExample) (199/100))
#guard !(check (coeffRun swapExample) 100)
#guard check (coeffRun (0 : Table 0)) 0

example : ∃ t, ExecutesSlice (M := Q) 22 (test.program 0)
    (.initList (.inl 0) (input.encode ⟨2,edgeExample⟩))
    (result.encode (psd edgeExample)) t ∧ t ≤ 3297 :=
  execute edgeExample (by decide)

end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
