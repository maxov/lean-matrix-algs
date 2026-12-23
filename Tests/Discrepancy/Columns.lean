import Applications.Discrepancy.Projection.Columns.Work

namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Cslib.GenericRAM

def twoRows : Problem := ⟨⟨2,2,!![1,0; 2,0],![1,1]⟩,0⟩
#guard result twoRows == (2,true,[0,1])
#guard result ⟨⟨0,0,0,0⟩,0⟩ == (0,false,[])
#guard result ⟨⟨0,2,0,![1,1]⟩,!![1/32,0; 0,0]⟩ == (1,true,[1,0])
#guard result ⟨⟨0,2,0,![1,1]⟩,1⟩ == (2,false,[])
#guard result ⟨⟨1,2,!![1,1],![1,2]⟩,0⟩ == (1,true,[1,-1])
#guard result ⟨⟨1,2,!![1,0],![0,1]⟩,0⟩ == (2,true,[0,1])

#guard budget twoRows+1 == 2722

example : ∃ t, ExecutesSlice (M := Q) 108 (program.program 41)
    (.initList (.inl 0) (input.encode twoRows)) (encoding.encode (result twoRows)) t ∧
    t ≤ budget twoRows+1 :=
  execute twoRows (by decide)

end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
