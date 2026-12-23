import Applications.Discrepancy.Projection.Matrix.Work
import Tests.Discrepancy.Basis

namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixDiscrepancy.Examples Cslib.GenericRAM MatrixAlgorithms.Dense

#guard (output ⟨3,2,rowsExample,![1,2]⟩).A == 0
#guard (output ⟨0,2,0,![1,1]⟩).A == 1
#guard (output ⟨1,2,!![1,0],![0,1]⟩).A == 1
#guard (output ⟨1,2,!![1,1],![1,2]⟩).A == !![1/3,-2/3; -1/3,2/3]

example : ∃ t, ExecutesSlice (M := Q) 110 (projector.program 38)
    (.initList (.inl 0) (request.encode ⟨3,2,rowsExample,![1,2]⟩))
    ((squareEnc ℚ).encode (output ⟨3,2,rowsExample,![1,2]⟩)) t ∧ t ≤ projectBudget 3 2+1 :=
  realizes_projector.executesSlice (a := ⟨3,2,rowsExample,![1,2]⟩)
    (s := (State.initList (M := Q) (.inl 0) (request.encode ⟨3,2,rowsExample,![1,2]⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,capacity (by decide) le_rfl (by omega)⟩
    (projectorPC.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))

end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
