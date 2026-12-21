import GraphAlgorithms.Cut.ChooseWork
import AlgorithmTests.Graph.Cut

namespace GraphAlgorithms.Cut.Checks
open Electrical (path left)
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

theorem tie_time :
    ∃ j, ExecutesSlice (M := real) 32 (compareSides.program 16)
      (.initList (.inl 0) (contestEnc.encode ⟨4,3,path,{0},{3}⟩))
      (vectorEnc.encode (List.ofFn (indicator ({0} : Finset (Fin 4))))) j ∧ j ≤ 287 := by
  have other : expansion path {3} = 1 := by
    rw [expansion,show balance ({3} : Finset (Fin 4)) = 1 by decide,capacity,Fin.sum_univ_three,
      ite_eq_left (by decide),ite_eq_left (by decide),ite_eq_right (by decide)]
    norm_num [path]
  have run := contestTime ⟨4,3,path,{0},{3}⟩ (w := 32) (by decide)
  simpa only [chosen,winner,endpoint,other,le_refl,ite_true] using run

theorem better_fallback : winner path {0} left = left := by
  have h : expansion path left = 1/2 := congrArg Score.ratio path_score
  rw [winner,endpoint,h,ite_eq_right (by norm_num)]

end
end GraphAlgorithms.Cut.Checks
