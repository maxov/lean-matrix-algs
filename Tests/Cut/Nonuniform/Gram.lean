import Applications.Cut.Nonuniform.Gram.Work

namespace SC.GramRAM
open SC.Scores (Q)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic MatrixAlgorithms.Dense

-- The first pivot zeros the entire second row. The last pivot emits
-- two copies of its column, ahead of the first pivot's contribution.
def singular : Input := symmetric ![![1,1,0],![1,1,0],![0,0,2]]
  (by decide +kernel) 1 (by unfold Small; decide +kernel)

#guard List.ofFn (flat (answer singular).A) == [0,0,1,0,0,1,1,1,0]
#guard (answer singular).m == 3

example : ∃ t, ExecutesSlice (M := Q) 12 (program.program 8)
    (.initList (.inl 0) (encoding.encode singular))
    ((tableEnc ℚ).encode (answer singular)) t ∧ t ≤ 13950058 := by
  rw [show 13950058 = budget singular+1 by decide +kernel]
  exact execute singular (by decide) (by decide +kernel)

end SC.GramRAM
