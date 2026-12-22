import Algorithms.Laplacian.Schur.Coalesce.Work

namespace GraphAlgorithms.Coalesce.Checks
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic MatrixAlgorithms
noncomputable section

def exampleGraph : Graph 2 4 :=
  ⟨![0,1,1,0],![1,0,1,1],![2,3,7,0],by intro i; fin_cases i <;> norm_num⟩

theorem sum : totals exampleGraph = ![0,5,0,7] := by
  funext i
  fin_cases i <;> norm_num [totals,Graph.gather,Fin.sum_univ_succ,key,exampleGraph,
    show finProdFinEquiv ((0 : Fin 2),(1 : Fin 2)) = 1 by decide,
    show finProdFinEquiv ((1 : Fin 2),(1 : Fin 2)) = 3 by decide]

theorem single : ∃ j, ExecutesSlice (M := real) 32 (program.program 18)
    (.initList (.inl 0) (enc.encode ⟨2,4,exampleGraph⟩))
    [.inl 1,.inl 0,.inl 1,.inl 1,.inl 1,.inr 5,.inl 2] j ∧ j ≤ 214 := by
  have hw : Cslib.WordRAM.logWidth 8 (2*2+4) ≤ 32 := by decide
  obtain ⟨j,run,le,_⟩ := sparsify exampleGraph hw
  change ExecutesSlice (M := real) _ _ _ (enc.encode ⟨2,_,Elim.graph (edges (totals exampleGraph))⟩) j at run
  have eq : edges (totals exampleGraph) = [⟨0,1,5,by norm_num⟩] := by
    rw [sum]
    norm_num [edges,List.finRange_succ,emit,Fin.divNat,Fin.modNat]
  rw [eq] at run le
  exact ⟨_,run,le⟩

end
end GraphAlgorithms.Coalesce.Checks
