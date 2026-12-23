import Applications.Discrepancy.Gaussian.Inverse.Work
import Tests.Discrepancy.Rational

namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open MatrixDiscrepancy.Examples Cslib.GenericRAM

#guard doubled swapExample 0 3 == -1
#guard doubled swapExample 2 1 == 1
#guard doubled swapExample 3 2 == 3

example : ∃ t, ExecutesSlice (M := Q) 20 (program.program 30)
    (.initList (.inl 0) (input.encode ⟨2,swapExample⟩))
    (input.encode ⟨2,inverse swapExample⟩) t ∧ t ≤ 4026 :=
  execute swapExample (by decide)

example : ∃ t, ExecutesSlice (M := Q) 20 (program.program 30)
    (.initList (.inl 0) (input.encode ⟨2,edgeExample⟩))
    (input.encode ⟨2,inverse edgeExample⟩) t ∧ t ≤ 4026 :=
  execute edgeExample (by decide)

example : ∃ t, ExecutesSlice (M := Q) 10 (program.program 30)
    (.initList (.inl 0) (input.encode ⟨0,0⟩))
    (input.encode ⟨0,inverse 0⟩) t ∧ t ≤ 46 :=
  execute (0 : Table 0) (by decide)

end MatrixDiscrepancy.Gaussian.Exact.RAM.Double
