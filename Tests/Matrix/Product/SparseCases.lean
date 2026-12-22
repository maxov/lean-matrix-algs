import Algorithms.Matrix.Sparse.MulVec
import Algorithms.Matrix.Sparse.Transpose

/-! Assembled coordinate-list multiplication, including setup and halt. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

def duplicate : Input := ⟨⟨2,1,2, ⟨![0,0], ![0,0], ![3,4]⟩⟩, ![5]⟩

example : ∃ t, ExecutesSlice (M := real) 8 (program.program 16)
    (.initList (.inl 0) (enc.encode duplicate)) [.inl 2,.inr 35,.inr 0] t ∧ t ≤ 65 := by
  have ok : ready 8 duplicate (initial (enc.encode duplicate)) := by
    refine ⟨⟨le_rfl, ⟨by decide, ?_⟩, rfl⟩, by decide⟩
    change ∀ v ∈ ([.inl 2,.inl 0,.inl 0,.inl 2,.inl 0,.inl 0,.inl 2,.inr 3,.inr 4,
      .inl 2,.inl 1,.inr 5] : Cells), admissible 8 v = true
    simp [admissible]
  have run := mulVec_time.executesSlice ok (by decide)
  have h : duplicate.A.matrix.mulVec duplicate.x = ![35,0] := by
    funext i
    rw [mul_apply]
    change Fin 2 at i
    change (∑ l : Fin 2, if i = (![0,0] : Fin 2 → Fin 2) l then (![3,4] : Vec 2) l * 5 else 0) = (![35,0] : Vec 2) i
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num
  unfold result at run
  rw [h] at run
  exact run

def noEntries : Input := ⟨⟨2,0,0, ⟨Fin.elim0, Fin.elim0, 0⟩⟩, 0⟩

example : ∃ t, ExecutesSlice (M := real) 8 (program.program 16)
    (.initList (.inl 0) (enc.encode noEntries)) [.inl 2,.inr 0,.inr 0] t ∧ t ≤ 33 := by
  have ok : ready 8 noEntries (initial (enc.encode noEntries)) := by
    refine ⟨⟨le_rfl, ⟨by decide, ?_⟩, rfl⟩, by decide⟩
    change ∀ v ∈ ([.inl 0,.inl 0,.inl 0,.inl 2,.inl 0] : Cells), admissible 8 v = true
    simp [admissible]
  have run := mulVec_time.executesSlice ok (by decide)
  have h : noEntries.A.matrix.mulVec noEntries.x = 0 := by
    funext i
    rw [mul_apply]
    have : IsEmpty (Fin noEntries.z) := inferInstanceAs (IsEmpty (Fin 0))
    simp
  unfold result at run
  rw [h] at run
  exact run

-- The dimension may be the largest fitting word even for an empty table.
def wide : Table := ⟨0,255,0,⟨Fin.elim0, Fin.elim0, 0⟩⟩

example : ∃ t, ExecutesSlice (M := real) 8 (Transpose.program.program 13)
    (.initList (.inl 0) (tableEnc.encode wide)) [.inl 0,.inl 0,.inl 0,.inl 255,.inl 0] t ∧
      t ≤ 49 := by
  have ok : withSpace tableEnc 8 wide (initial (tableEnc.encode wide)) := by
    refine ⟨⟨le_rfl, ⟨by decide, ?_⟩, rfl⟩, by decide⟩
    change ∀ v ∈ ([.inl 0,.inl 0,.inl 0,.inl 0,.inl 255] : Cells), admissible 8 v = true
    simp [admissible]
  exact transpose_time.executesSlice ok (by decide)

end
end MatrixAlgorithms.COO
