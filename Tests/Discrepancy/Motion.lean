import Applications.Discrepancy.Rounding.Motion.Trial

namespace MatrixDiscrepancy.Algorithm.Motion
open Cslib.GenericRAM
open Gaussian.Exact.RAM (Q output)

private def left : Velocity := ⟨1,1/3,12,-1/8,0,by norm_num,by norm_num,by norm_num⟩
private def right : Velocity := ⟨1,1/3,12,1/8,0,by norm_num,by norm_num,by norm_num⟩

#guard move left == (1/3,12)
#guard move right == (1/3+1/8,12)
#guard rndRat 2 (-1/128) == 0
#guard rndRat 2 (-3/128) == -1/64

example : ∃ t, ExecutesSlice (M := Q) 8 (program.program 0)
    (.initList (.inl 0) (input.encode left))
    (output.encode (move left)) t ∧ t ≤ 452 := by
  have h : 96+4*left.k+44*height left = 452 := by decide +kernel
  simpa only [h] using execute left (w := 8) (by decide)

end MatrixDiscrepancy.Algorithm.Motion
