import Algorithms.Machine.Record.Prefix
import Algorithms.Machine.RAM.Prefix
import Algorithms.Matrix.Indexed.GatherScatter
import Algorithms.Matrix.Vector.Cells

/-! Serialize resident index and field columns in the standard list
encoding. A single cursor can write a sequence of mixed columns. -/
noncomputable section
namespace MatrixAlgorithms.Encode
open Kernel RAMLib RAMLib.Algebraic Record.Prefix Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m p w lo hi : ℕ} {s : D} {f : Fin m → Fin n} {x : Vec n}

abbrev localData (s : D) := Registers.view (Registers.initial (by decide : 7 ≤ 24)) s

def column (p n : ℕ) : Code real 7 := .seq (word n) (copy p n)

theorem vector (wide : hi < 2^w) (space : lo ≤ hi) (safe : p+n ≤ lo)
    (data : Holds s p x) :
    Writes (localData s) w lo hi (column p n) (vectorEnc.encode (List.ofFn x)) (3+(7*n+6)) := by
  rw [vector_cells]
  exact (word_spec wide (by omega : n < 2^w)).seq (copy_spec wide space safe
    (fieldCells_length x) data.cells (fieldCells_valid w x))

theorem index (wide : hi < 2^w) (space : lo ≤ hi) (safe : p+m ≤ lo)
    (dim : n < 2^w) (data : Indices s p f) :
    Writes (localData s) w lo hi (column p m) (indexEnc.encode (indices f)) (3+(7*m+6)) := by
  let xs := List.ofFn fun i => Sum.inl (β := ℝ) (f i).val
  have valid : Record.Valid w xs := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact decide_eq_true ((f i).isLt.trans dim)
  have input : OutputsSlice s.mem p xs := by
    intro i hi
    simpa [xs] using data ⟨i,by simpa [xs] using hi⟩
  rw [index_cells]
  exact (word_spec wide (by omega : m < 2^w)).seq (copy_spec wide space safe
    List.length_ofFn input valid)

end MatrixAlgorithms.Encode
