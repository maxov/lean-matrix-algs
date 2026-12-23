import Algorithms.Matrix.Sparse.MulVec

/-! Two entries in the same position contribute separately. The other row is empty. -/
namespace Examples.Sparse
open MatrixAlgorithms
noncomputable section

def input : COO.Input := ⟨⟨2, 1, 2, ⟨![0, 0], ![0, 0], ![3, 4]⟩⟩, ![5]⟩

theorem duplicate_entries : Matrix.Sparse.mulVec input = [35, 0] := by
  rw [Matrix.Sparse.mulVec_correct]
  change (List.ofFn fun i : Fin 2 => ∑ j : Fin 2,
    if i = (![0, 0] : Fin 2 → Fin 2) j then (![3, 4] : Vec 2) j * 5 else 0) = _
  norm_num [List.ofFn_succ, Fin.sum_univ_two]

-- The instruction bound counts both entries, even though they share a position.
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
theorem through_halt {w : ℕ} (width : Cslib.WordRAM.logWidth 8 (COO.extent input) ≤ w)
    (fits : InputFits w (COO.enc.encode input)) :
    ∃ t, ExecutesSlice (M := real) w (Matrix.Sparse.mulVec_program.program 16)
      (.initList (.inl 0) (COO.enc.encode input))
      (vectorEnc.encode (Matrix.Sparse.mulVec input)) t ∧ t ≤ 65 :=
  Matrix.Sparse.mulVec_run input width fits

end
end Examples.Sparse
