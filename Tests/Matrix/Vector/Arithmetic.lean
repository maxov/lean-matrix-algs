import Algorithms.Matrix.Vector.LowerBound
import Algorithms.Matrix.Vector.Composition
import Algorithms.Matrix.Vector.Fold

/-! Test the full programs on empty inputs. The proofs go through the input representations,
the assembled instructions and their halt, including the one-cell length of an empty output. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

def empty : PairInput := ⟨0, 0, 0⟩
def emptyScale (c : ℝ) : ScaleInput := ⟨0, 0, c⟩

theorem emptyPairEntry : entry pairEnc 8 empty (initial (pairEnc.encode empty)) := by
  refine ⟨le_rfl, ⟨by decide, ?_⟩, rfl⟩
  change ∀ v ∈ ([.inl 0, .inl 0] : Cells), admissible 8 v = true
  simp [admissible]

example : ∃ n, ExecutesSlice (M := real) 8 (addProgram.program 0)
    (.initList (.inl 0) (pairEnc.encode empty)) [.inl 0] n ∧ n ≤ 9 :=
  add_time.executesSlice emptyPairEntry (by decide)

example : ∃ n, ExecutesSlice (M := real) 8 (diagonalProgram.program 0)
    (.initList (.inl 0) (pairEnc.encode empty)) [.inl 0] n ∧ n ≤ 9 :=
  diagonal_time.executesSlice emptyPairEntry (by decide)

example : ∃ n, ExecutesSlice (M := real) 8 (dotProgram.program 0)
    (.initList (.inl 0) (pairEnc.encode empty)) [.inr 0] n ∧ n ≤ 11 := by
  have h := dot_time.executesSlice emptyPairEntry (by decide)
  have e : inner empty = 0 := by simp [inner, empty, dotProduct]
  rw [e, encField_encode] at h
  exact h

example (c : ℝ) : ∃ n, ExecutesSlice (M := real) 8 (scaleProgram.program 0)
    (.initList (.inl 0) (scaleEnc.encode (emptyScale c))) [.inl 0] n ∧ n ≤ 9 := by
  apply scale_time.executesSlice (a := emptyScale c) (s := initial (scaleEnc.encode (emptyScale c)))
  · refine ⟨le_rfl, ⟨?_, ?_⟩, rfl⟩
    · change 2 ≤ 2^8
      decide
    · change ∀ v ∈ ([.inl 0, .inr c] : Cells), admissible 8 v = true
      simp [admissible]
  · decide

-- A nonempty input checks the order of multiplication and summation in the public contract.
example : inner ⟨2, ![2, -3], ![4, 5]⟩ = -7 := by
  change dotProduct (![2, -3] : Vec 2) ![4, 5] = -7
  rw [dotProduct, Fin.sum_univ_two]
  norm_num

def nonzero : PairInput := ⟨1,fun _ => 1,fun _ => 2⟩

example : ExecutesSlice (M := real) 8 (addProgram.program 0)
    (.initList (.inl 0) (pairEnc.encode empty)) [.inl 0] 9 :=
  add_exact (a := empty) rfl (initial_slice _) le_rfl (by decide)

example : ∃ t, ExecutesSlice (M := real) 8 (twiceProgram.program 0)
    (.initList (.inl 0) (pairEnc.encode empty)) [.inl 0] t ∧ t ≤ 12 :=
  twice_time.executesSlice emptyPairEntry (by decide)

-- Reading [7, 2] backwards would return 5 instead of -5.
example : ∃ t, ExecutesSlice (M := real) 8
    ((scalarProgram 8 (Kernel.fold (.op (.alu .sub 8 ![9,8])))).program 0)
    (.initList (.inl 0) (vectorEnc.encode [7,2])) [.inr (-5)] t ∧ t ≤ 21 := by
  have sub : Kernel.Binary (.op (.alu .sub 8 ![9,8])) (fun u v => v-u) 1 :=
    Kernel.binary_one rfl (fun _ _ _ _ hu hv => RAMLib.Algebraic.exec_sub hv hu)
  have ok : entry vectorEnc 8 [7,2] (initial (vectorEnc.encode [7,2])) := by
    refine ⟨le_rfl,⟨by decide,?_⟩,rfl⟩
    change ∀ v ∈ ([.inl 2,.inr 7,.inr 2] : Cells), admissible 8 v = true
    simp [admissible]
  have h := (fold_time sub).executesSlice ok (by decide)
  norm_num [encField_encode] at h
  exact h

end
end MatrixAlgorithms.Vector
