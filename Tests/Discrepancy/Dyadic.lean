import Applications.Discrepancy.Gaussian.Dyadic.Work

namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Cslib.GenericRAM RAMLib.Algebraic

#guard gap 0 7 == 1
#guard gap 100 0 == 1 / (2^107 : ℚ)
#guard gap 100 (calls 100) == 2^100
#guard search (0 : Table 0) == 0
#guard searchHeight (!![(1/257,0)] : Table 1) == 9

example : ∃ t, ExecutesSlice (M := Q) 22 (algorithm.program 0)
    (.initList (.inl 0) (input.encode ⟨1,!![(4,0)]⟩))
    (Rational.scalar.encode (search (!![(4,0)] : Table 1))) t ∧ t ≤ 2480 := by
  have h : searchHeight (!![(4,0)] : Table 1) = 2 := by
    simp [searchHeight,realTrace,height]; decide
  simpa only [h,show time 1 2 = 2480 by decide] using
    execute (!![(4,0)] : Table 1) (w := 22) (by decide)

end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
