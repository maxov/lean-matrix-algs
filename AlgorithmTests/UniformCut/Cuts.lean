import AlgorithmTests.Graph.Cut
import SparsestCut.Uniform.Score.List

/-! Regression checks for the list and finite-set representations of a cut. -/
namespace UniformCut.Checks
open GraphAlgorithms GraphAlgorithms.Electrical GraphAlgorithms.Cut.Checks RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic MatrixAlgorithms
noncomputable section

private def reversedLeft : Sides.Side ℝ (List.finRange 4) :=
  ⟨[1, 0], by decide, (bal_pos_iff _ (by decide)).mpr (by unfold Cut.Valid; decide)⟩

def listedPath : Listed := ⟨4,3,path,reversedLeft⟩

/-- The program reads 1 then 0. The input contains no membership vector. -/
theorem path_list :
    ∃ t, ExecutesSlice (M := real) 8 (scoreList.program 11)
        (.initList (.inl 0) (Listed.enc.encode listedPath)) [.inr 1,.inr 2,.inr (1/2)] t ∧
      t ≤ 179 := by
  obtain ⟨_,⟨t,le,run⟩,_,ans,_⟩ := scoreList_spec listedPath
    (by decide : 6 ≤ 8) rfl (initial_slice _) (by decide)
  have out : quantities path reversedLeft = (1,2,1/2) := by
    rw [quantities,cost_eq,bal_eq _ reversedLeft.property.1,value_eq,
      show reversedLeft.val.toFinset = left by decide]
    have h := path_score
    simp only [Cut.score,Cut.Score.mk.injEq] at h
    rw [h.1,h.2.1,h.2.2]
    norm_num
  have exec := ans.halt run (by decide)
  change ExecutesSlice (M := real) 8 _ _ (quantitiesEnc.encode (quantities path reversedLeft)) _ at exec
  rw [out] at exec
  exact ⟨_,exec,by change t ≤ 178 at le; omega⟩

/-- Both orientations of the parallel edges count, while the loop contributes zero. -/
theorem parallel_value :
    Sides.value (List.finRange 3) (List.finRange 4) parallel.weight parallel.src parallel.dst
      (side {0} (by unfold Cut.Valid; decide)) = 5 := by
  rw [value_eq, side_toFinset, parallel_score]

end
end UniformCut.Checks
