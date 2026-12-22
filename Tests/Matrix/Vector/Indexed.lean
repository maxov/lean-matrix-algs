import Algorithms.Matrix.Indexed.GroupPairs
import Algorithms.Matrix.Indexed.WeightedScatter
import Algorithms.Matrix.Vector.Total

/-! Duplicate keys and the zero-request boundary, through assembly and halt. -/
namespace MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

-- Equal pairs select the last position. Matching only one component
-- leaves a separate representative.
example :
    let x : Fin 4 → Fin 4 := ![0,1,0,0]
    let y : Fin 4 → Fin 4 := ![1,1,0,1]
    List.ofFn (RAMLib.Sequence.lastMatch fun i => (x i,y i)) = [3,1,2,3] := by decide +kernel

def repeatKey : Lookup := ⟨2, 1, fun _ => 0, fun _ => 3⟩
def repeatAdd : Add := ⟨repeatKey, ![4,5]⟩

example : ∃ t, ExecutesSlice (M := real) 8 (gatherProgram.program 0)
    (.initList (.inl 0) (lookupEnc.encode repeatKey)) [.inl 2,.inr 3,.inr 3] t ∧ t ≤ 28 := by
  have ready : entry lookupEnc 8 repeatKey (initial (lookupEnc.encode repeatKey)) := by
    refine ⟨le_rfl, ⟨by decide, ?_⟩, rfl⟩
    change ∀ v ∈ ([.inl 2,.inl 0,.inl 0,.inl 1,.inr 3] : Cells), admissible 8 v = true
    simp [admissible]
  exact gather_time.executesSlice ready (by decide)

example : ∃ t, ExecutesSlice (M := real) 8 (scatterProgram.program 5)
    (.initList (.inl 0) (addEnc.encode repeatAdd)) [.inl 1,.inr 12] t ∧ t ≤ 34 := by
  have ready : entry addEnc 8 repeatAdd (initial (addEnc.encode repeatAdd)) := by
    refine ⟨le_rfl, ⟨by decide, ?_⟩, rfl⟩
    change ∀ v ∈ ([.inl 2,.inr 4,.inr 5,.inl 2,.inl 0,.inl 0,.inl 1,.inr 3] : Cells),
      admissible 8 v = true
    simp [admissible]
  have run := scatter_time.executesSlice ready (by decide)
  have eq : updated repeatAdd = [12] := by
    change [3 + ∑ i : Fin 2, (![4,5] : Vec 2) i] = ([12] : List ℝ)
    rw [Fin.sum_univ_two]
    norm_num
  rw [eq] at run
  exact run

def duplicates : Updates := ⟨3,2,![0,0,1],![4,5,0]⟩

-- All three updates are charged, including the zero increment.
example : ExecutesSlice (M := real) 8 (weighted.program 5)
    (.initList (.inl 0) (updatesEnc.encode duplicates)) [.inl 2,.inr 9,.inr 0] 59 := by
  obtain ⟨_,run,out,_⟩ := weighted_spec duplicates rfl (initial_slice _) (by decide : _ < 2^8)
  have eq : result duplicates = [9,0] := by
    change List.ofFn (Kernel.scattered (![0,0,1] : Fin 3 → Fin 2) ![4,5,0] 0) = _
    norm_num [Kernel.scattered,List.ofFn_succ,Fin.sum_univ_three]
  rw [eq] at out
  exact out.halt run (by decide)

example : ExecutesSlice (M := real) 8 (weighted.program 5)
    (.initList (.inl 0) [.inl 0,.inl 0,.inl 0]) [.inl 0] 18 := by
  obtain ⟨_,run,out,_⟩ := weighted_spec ⟨0,0,Fin.elim0,0⟩ rfl (initial_slice _) (by decide : _ < 2^8)
  exact out.halt run (by decide)

def full : Add := ⟨⟨0, 253, Fin.elim0, 0⟩, 0⟩

-- Exactly 256 cells fit. No pointer to cell 256 is needed.
example : ∃ t, ExecutesSlice (M := real) 8 (scatterProgram.program 5)
    (.initList (.inl 0) (addEnc.encode full)) (vectorEnc.encode (List.ofFn (0 : Vec 253))) t ∧
    t ≤ 12 := by
  have ready : entry addEnc 8 full (initial (addEnc.encode full)) := by
    refine ⟨le_rfl, ⟨?_, ?_⟩, rfl⟩
    · change (vectorEnc.encode (List.ofFn full.values) ++ lookupEnc.encode full.toLookup).length ≤ 2^8
      rw [List.length_append, vector_length, length]
      decide
    · change ∀ v ∈ ([.inl 0,.inl 0] ++ vectorEnc.encode (List.ofFn (0 : Vec 253)) : Cells),
        admissible 8 v = true
      rw [vector_cells]
      simp [admissible]
  have run := scatter_time.executesSlice ready (by decide)
  have eq : updated full = List.ofFn (0 : Vec 253) := by
    simp [updated, full, Kernel.scattered, Pi.zero_def]
  rw [eq] at run
  exact run

end
end MatrixAlgorithms.Indexed
