import Algorithms.Matrix.Vector.Pointwise

namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

example (x y : ℝ) : ∃ t, ExecutesSlice (M := real) 8 ((zipProgram (checkedDiv 8 9 10)).program 0)
    (.initList (.inl 0) (pairEnc.encode ⟨2,![x,y],![0,2]⟩)) [.inl 2,.inr 0,.inr (y/2)] t ∧
      t ≤ 35 := by
  let a : PairInput := ⟨2,![x,y],![0,2]⟩
  have ok : entry pairEnc 8 a (initial (pairEnc.encode a)) := by
    refine ⟨le_rfl,⟨?_,?_⟩,rfl⟩
    · change 6 ≤ 2^8
      decide
    · change ∀ v ∈ ([.inl 2,.inr x,.inr y,.inl 2,.inr 0,.inr 2] : Cells), admissible 8 v = true
      simp [admissible]
  have run := (zip_time divide).executesSlice ok (by decide)
  have eq : pointwise (· / ·) a = [0,y/2] := by
    change [x/0,y/2] = _
    rw [div_zero]
  rw [eq] at run
  exact run

end
end MatrixAlgorithms.Vector
