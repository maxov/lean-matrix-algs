import Applications.Discrepancy.Projection.Basis.Work
import Tests.Discrepancy.Rational

namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixDiscrepancy.Examples Cslib.GenericRAM MatrixAlgorithms.Dense

#guard (result rowsExample).1 == [1,0,1]
#guard List.ofFn (flat (result rowsExample).2.A) == [1,0,0,1]
#guard (result (0 : Matrix (Fin 0) (Fin 3) ℚ)).1 == []
#guard (result (0 : Matrix (Fin 3) (Fin 0) ℚ)).1 == [0,0,0]
#guard (result (0 : Matrix (Fin 3) (Fin 0) ℚ)).2.m == 0

example : ∃ t, ExecutesSlice (M := Q) 81 (program.program 24)
    (.initList (.inl 0) ((tableEnc ℚ).encode ⟨3,2,rowsExample⟩))
    (encoding.encode (result rowsExample)) t ∧ t ≤ 6349 :=
  execute rowsExample (by decide)

end MatrixDiscrepancy.RationalProjector.RowSelect.RAM
