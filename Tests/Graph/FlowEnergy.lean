import Algorithms.Graph.Energy.Flow

namespace GraphAlgorithms
open MatrixAlgorithms MatrixAlgorithms.Vector MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

private def check : PairInput := ⟨2,![0,3],![7,-2]⟩

example : ∃ t, ExecutesSlice (M := real) 8 ((reducePair loss).program 0)
    (.initList (.inl 0) (pairEnc.encode check)) [.inr 12] t ∧ t ≤ 31 := by
  have ok : entry pairEnc 8 check (initial (pairEnc.encode check)) := by
    refine ⟨le_rfl,⟨by decide,?_⟩,rfl⟩
    change ∀ v ∈ ([.inl 2,.inr 0,.inr 3,.inl 2,.inr 7,.inr (-2)] : Cells), admissible 8 v = true
    simp [admissible]
  have h := flowEnergy_time.executesSlice ok (by decide)
  have val : flowEnergy check = 12 := by
    change (∑ i : Fin 2, (![0,3] i : ℝ) * (![7,-2] i : ℝ)^2) = 12
    norm_num [Fin.sum_univ_two]
  rw [val,encField_encode] at h
  exact h

end
end GraphAlgorithms
