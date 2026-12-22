import Algorithms.Graph.Electrical.Power.Work
import Mathlib.Tactic.FinCases

namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {n m w p j k : ℕ} {s t : D} {G : Graph n m} {x y : Vec n}

def edge : Graph 2 1 := ⟨fun _ => 0,fun _ => 1,fun _ => 1/2,fun _ => by norm_num⟩
def trial : Request × ℕ := (⟨2,1,edge,![2,0]⟩,9)

theorem first : iter edge ![2,0] 1 = ![1/2,-1/2] := by
  rw [iter,iter]
  symm
  apply unique
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Graph.lap_apply,Graph.transpose_apply]
  funext i
  fin_cases i <;> norm_num [Graph.gather,Graph.flux,center,edge,Fin.sum_univ_two]

theorem boundary : count edge ![2,0] 9 = 1 ∧ flag edge ![2,0] 9 = 1 := by
  have h : hit edge ![2,0] 0 := by
    rw [hit,first,Good,Graph.energy_eq]
    norm_num [edge,dotProduct,Fin.sum_univ_two]
  obtain ⟨_,lt,rem⟩ := count_spec edge ![2,0] 9
  have := mt (lt 0) (not_not.mpr h)
  rcases rem with ⟨_,_,miss⟩|⟨b,i,eq,_⟩
  · exact False.elim (miss 0 (by decide) h)
  exact ⟨by omega,b⟩

example : ∃ j, ExecutesSlice (M := real) (Cslib.WordRAM.logWidth 10 (size trial)) (program.program 14)
    (.initList (.inl 0) (inputEnc.encode trial))
    (outputEnc.encode ([1/2,-1/2],1,1)) j ∧ j ≤ 939 := by
  have h := execute trial le_rfl
  dsimp only [result,budget,trial] at h
  rw [boundary.1,boundary.2,first] at h
  exact h

example : count G (0 : Vec n) k = k ∧ flag G (0 : Vec n) k = 0 := by
  have zero (i : ℕ) : iter G (0 : Vec n) i = 0 := by
    induction i with
    | zero => funext j; simp [iter,center]
    | succ i ih => simp [iter,ih]
  have miss : ¬ found G 0 k := by simp [found,hit,Good,zero]
  simp [count,flag,miss]

end
end GraphAlgorithms.Electrical.Power
