import Algorithms.Matrix.Sparse.Encoding
import Algorithms.Matrix.Workspace.Load

/-! Address and word bounds for encoded pages, including padding and sparse indices. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

theorem fits {h : ℕ} {args : ℕ → Cell} {data : ℕ → Cells}
    (room : 64+32*a < 2^w) (le : h ≤ 32)
    (valid : ∀ j, 34 ≤ j → j < 64 → admissible w (args j) = true)
    (ok : ∀ i < h, Record.Valid w (data i)) :
    InputFits w (encode a h args data) := by
  constructor
  · rw [length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right a le) _).trans room.le
  intro v hv
  rcases List.mem_append.mp hv with header|cells
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp header
    exact register_valid room valid i
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp cells
  have pos : 0 < a := Nat.pos_of_ne_zero (by
    intro eq
    have := i.isLt
    simp [eq] at this)
  have lt := (Nat.div_lt_iff_lt_mul pos).mpr i.isLt
  generalize eq : (data (i.val/a))[i.val%a]? = val
  cases val with
  | none => exact decide_eq_true (Nat.two_pow_pos w)
  | some v => exact ok _ lt v (List.mem_of_getElem? eq)

theorem fields_valid (x : Vec n) : Record.Valid w (fields x) := by
  intro v hv
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hv
  rfl

theorem triples_valid (A : COO m n z) (hm : m < 2^w) (hn : n < 2^w) (hz : z < 2^w) :
    Record.Valid w (COO.triplesEnc.encode A.triples) := by
  intro v hv
  change v ∈ indexEnc.encode (indices A.row) ++ (indexEnc.encode (indices A.col) ++
    vectorEnc.encode (List.ofFn A.value)) at hv
  simp only [index_cells,vector_cells,List.mem_append,List.mem_cons,List.mem_ofFn] at hv
  rcases hv with (rfl|⟨i,rfl⟩)|((rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩))
  · exact decide_eq_true hz
  · exact decide_eq_true ((A.row i).isLt.trans hm)
  · exact decide_eq_true hz
  · exact decide_eq_true ((A.col i).isLt.trans hn)
  · exact decide_eq_true hz
  · rfl

end
end MatrixAlgorithms.Workspace
