import Algorithms.Graph.Energy.Sum
import Algorithms.Graph.Cut.Call
import Algorithms.Graph.Incidence.Degree

/-! Assembled graph programs on parallel edges, a loop and isolated vertices. -/
namespace GraphAlgorithms.Cut.Checks
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open MatrixAlgorithms (Cells)
noncomputable section

-- Two parallel edges cross the cut. The loop contributes nothing.
def edges : Graph 3 3 := ⟨![0,0,2], ![2,2,2], ![2,3,7],
  by intro i; fin_cases i <;> norm_num⟩

def large : Instance := ⟨3,3,edges,{0,1},by unfold Valid; decide⟩

example : ∃ t, ExecutesSlice (M := real) 6 (scoreProgram.program 0)
    (.initList (.inl 0) (input large).cells) [.inr 5,.inr 1,.inr 5] t ∧ t ≤ 94 := by
  have fit : InputFits 6 (input large).cells := by
    refine ⟨by decide, ?_⟩
    change ∀ v ∈ ([.inl 3,.inl 0,.inl 2,.inr 2,.inl 0,.inl 2,.inr 3,
      .inl 2,.inl 2,.inr 7,.inl 3,.inr 1,.inr 1,.inr 0] : Cells), admissible 6 v = true
    simp [admissible]
  have h := score_run large 6 le_rfl fit
  have result : evaluateScore large = ⟨5,1,5⟩ := by
    change score edges {0,1} = _
    norm_num [score, expansion, balance, capacity, edges, Fin.sum_univ_succ, min_def]
  rw [result] at h
  simpa [outputEnc,large] using h

-- The side and its complement tie. The edge loop exits before its first read.
def tie : Instance := ⟨2,0,⟨Fin.elim0, Fin.elim0, 0, fun e => Fin.elim0 e⟩,{0},by unfold Valid; decide⟩

example : ∃ t, ExecutesSlice (M := real) 6 (scoreProgram.program 0)
    (.initList (.inl 0) (input tie).cells) [.inr 0,.inr 1,.inr 0] t ∧ t ≤ 37 := by
  have fit : InputFits 6 (input tie).cells := by
    refine ⟨by decide, ?_⟩
    change ∀ v ∈ ([.inl 0,.inl 2,.inr 1,.inr 0] : Cells), admissible 6 v = true
    simp [admissible]
  have h := score_run tie 6 le_rfl fit
  have result : evaluateScore tie = ⟨0,1,0⟩ := by
    change score (m := 0) (n := 2) tie.graph {0} = _
    norm_num [score, expansion, balance, capacity]
  rw [result] at h
  simpa [outputEnc,tie] using h

example : ¬ Valid (∅ : Finset (Fin 2)) := by unfold Valid; decide
example : ¬ Valid (Finset.univ : Finset (Fin 2)) := by unfold Valid; decide

end
end GraphAlgorithms.Cut.Checks

namespace GraphAlgorithms.Edges
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib MatrixAlgorithms MatrixAlgorithms.Operator
open scoped Matrix
open Cut.Checks (edges)
noncomputable section

private theorem assembled {F : Shape} (op : Family F) (z : Application F)
    (pc : (Application.program op).size < 2^8) (room : z.extent op < 2^8) :
    ∃ t, ExecutesSlice (M := real) 8 (Code.program (Application.program op) 16)
      (.initList (.inl 0) ((Application.enc op).encode z))
      (vectorEnc.encode (Application.result op z)) t ∧ t ≤ op.cost z.a z.x+11 := by
  obtain ⟨_,⟨t,h,run⟩,out,_⟩ := Application.run op z rfl (initial_slice _) room
  exact ⟨_,out.halt run pc,by omega⟩

private def inc : Application (fun m n => Graph n m) := ⟨3,3,edges,![4,6,1]⟩
private def tr : Application Graph := ⟨3,3,edges,![2,-3,8]⟩
private def lap : Application Network := ⟨3,3,⟨rfl,3,edges⟩,![4,6,1]⟩

example : ∃ t, ExecutesSlice (M := real) 8 (Code.program (Application.program incidence) 16)
    (.initList (.inl 0) ((Application.enc incidence).encode inc))
    [.inl 3,.inr 3,.inr 3,.inr 0] t ∧ t ≤ 64 := by
  have val : (edges.incidence *ᵥ ![4,6,1]) = ![3,3,0] := by
    funext i
    rw [Graph.incidence_apply]
    fin_cases i <;> norm_num [edges]
  have h := assembled incidence inc (by decide) (by decide)
  rw [show Application.result incidence inc = List.ofFn ![(3:ℝ),3,0] from congrArg List.ofFn val] at h
  exact h

example : ∃ t, ExecutesSlice (M := real) 8 (Code.program (Application.program transpose) 16)
    (.initList (.inl 0) ((Application.enc transpose).encode tr))
    [.inl 3,.inr (-1),.inr 0,.inr 1] t ∧ t ≤ 110 := by
  have val : (edges.incidenceᵀ *ᵥ ![2,-3,8]) = ![-1,0,1] := by
    rw [Graph.transpose_apply]
    funext i
    fin_cases i <;> norm_num [edges,Graph.gather,Fin.sum_univ_three]
  have h := assembled transpose tr (by decide) (by decide)
  rw [show Application.result transpose tr = List.ofFn ![(-1:ℝ),0,1] from congrArg List.ofFn val] at h
  exact h

example : ∃ t, ExecutesSlice (M := real) 8 (Code.program (Application.program laplacian) 16)
    (.initList (.inl 0) ((Application.enc laplacian).encode lap))
    [.inl 3,.inr 15,.inr 0,.inr (-15)] t ∧ t ≤ 155 := by
  have val : (edges.lap *ᵥ ![4,6,1]) = ![15,0,-15] := by
    rw [Graph.lap_apply,Graph.transpose_apply]
    funext i
    fin_cases i <;> norm_num [edges,Graph.gather,Graph.flux,Fin.sum_univ_three]
  have h := assembled laplacian lap (by decide) (by decide)
  rw [show Application.result laplacian lap = List.ofFn ![(15:ℝ),0,-15] from congrArg List.ofFn val] at h
  exact h

example : ∃ t, ExecutesSlice (M := real) 8 (Code.program degrees 16)
    (.initList (.inl 0) (graphEnc.encode ⟨3,3,edges⟩))
    [.inl 3,.inr 5,.inr 0,.inr 19] t ∧ t ≤ 104 := by
  obtain ⟨_,⟨t,h,run⟩,out,_⟩ := degree_run ⟨3,3,edges⟩ rfl (initial_slice _) (by decide : _ < 2^8)
  have val : edges.degree = ![5,0,19] := by
    funext i
    fin_cases i <;> norm_num [edges,Graph.degree,Graph.gather,Fin.sum_univ_three]
  have ex := out.halt run (by decide)
  change ExecutesSlice (M := real) 8 _ _ (vectorEnc.encode (List.ofFn edges.degree)) _ at ex
  rw [val] at ex
  exact ⟨_,ex,by change t ≤ 103 at h; omega⟩

private def isolated : Application Network :=
  ⟨2,2,⟨rfl,0,⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩⟩,![8,-3]⟩

example : ∃ t, ExecutesSlice (M := real) 8 (Code.program (Application.program laplacian) 16)
    (.initList (.inl 0) ((Application.enc laplacian).encode isolated))
    [.inl 2,.inr 0,.inr 0] t ∧ t ≤ 37 := by
  have val : (isolated.a.graph.lap *ᵥ isolated.x) = ![0,0] := by
    rw [Graph.lap_apply,Graph.transpose_apply]
    funext i
    fin_cases i <;> simp [isolated,Graph.gather]
  have h := assembled laplacian isolated (by decide) (by decide)
  rw [show Application.result laplacian isolated = List.ofFn ![(0:ℝ),0] from
    congrArg List.ofFn val] at h
  exact h

end
end GraphAlgorithms.Edges

namespace GraphAlgorithms.EnergySum
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

private def parallel : Input := ⟨3,3,Cut.Checks.edges,![1,0,0],![3,6,1]⟩

example : ∃ t, ExecutesSlice (M := real) 8 (program.program 19)
    (.initList (.inl 0) (enc.encode parallel)) [.inr 45] t ∧ t ≤ 232 := by
  obtain ⟨_,⟨t,le,run⟩,ans,_⟩ := energy_of_sum parallel rfl (initial_slice _) (by decide : _ < 2^8)
  have h : energy parallel = 45 := by
    change Cut.Checks.edges.energy (![1,0,0]+![3,6,1]) = _
    rw [Graph.energy_eq,Fin.sum_univ_three]
    norm_num [Cut.Checks.edges]
  rw [h] at ans
  exact ⟨_,ans.halt run (by decide),by change t ≤ 231 at le; omega⟩

end
end GraphAlgorithms.EnergySum
