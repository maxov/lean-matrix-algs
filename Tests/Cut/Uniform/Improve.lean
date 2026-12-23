import Applications.Cut.Uniform.LocalSearch.Work
import Algorithms.Graph.Examples.Theory.Path

/-! The first pass rejects an empty cut, then accepts vertex 1.
The second pass rejects all four moves. -/
namespace UniformCut.RAM.Improve.Checks
open GraphAlgorithms Cut Electrical MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

private def startSide : Finset (Fin 4) := {0}
private def inputPath : Instance := ⟨4,3,path,startSide,by unfold Valid; decide⟩

private theorem first : pass path startSide = left := by
  change step path (step path (step path (step path startSide 0) 1) 2) 3 = left
  norm_num [step,prefer,flip,denom,sparsity,capacity,Fin.sum_univ_three,path,startSide,left]
  decide

private theorem second : pass path left = left := by
  change step path (step path (step path (step path left 0) 1) 2) 3 = left
  norm_num [step,prefer,flip,denom,sparsity,capacity,Fin.sum_univ_three,path,left]

private theorem improves : (search path).more startSide = true := by
  simp only [search,first,decide_eq_true_eq]
  norm_num [sparsity,capacity,Fin.sum_univ_three,path,startSide,left]

private theorem stop : (search path).more left = false := by
  simp [search,second]

example : ∃ j, ExecutesSlice (M := real) 32 (Search.program.program 13)
    (.initList (.inl 0) (encoding.encode inputPath)) (vectorEnc.encode (List.ofFn (indicator left))) j ∧
    j ≤ 1068 := by
  have output : Search.answer inputPath = List.ofFn (indicator left) := by
    change List.ofFn (indicator ((search path).finish startSide)) = _
    rw [RAMLib.TailRec.finish,dite_eq_left improves,show (search path).next startSide = left from first,
      RAMLib.TailRec.finish,dite_eq_right (by simp [stop])]
  obtain ⟨j,run,le⟩ := Search.run inputPath (w := 32) (by decide)
  rw [output] at run
  change Search.budget path startSide + 1 ≥ j at le
  unfold Search.budget at le
  rw [RAMLib.TailRec.total,dite_eq_left improves,show (search path).next startSide = left from first,
    RAMLib.TailRec.total,dite_eq_right (by simp [stop])] at le
  exact ⟨j,run,le⟩

end
end UniformCut.RAM.Improve.Checks
