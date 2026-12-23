import Algorithms.Matrix.Core.Memory
import Algorithms.Machine.Record.Arrays

/-! Append the entries of a resident vector without its length word.
This is the payload shared by vector encodings and sparse records. -/
noncomputable section
namespace MatrixAlgorithms
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n p : ℕ} {s : D} {x : Vec n}

def fieldCells (x : Vec n) : Cells := List.ofFn fun i => .inr (x i)

@[simp] theorem fieldCells_length (x : Vec n) : (fieldCells x).length = n := List.length_ofFn

theorem Holds.cells (h : Holds s p x) : OutputsSlice s.mem p (fieldCells x) := by
  intro i hi
  simpa [fieldCells] using h ⟨i,by simpa [fieldCells] using hi⟩

theorem fieldCells_valid (w : ℕ) (x : Vec n) : Record.Valid w (fieldCells x) := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  rfl

end MatrixAlgorithms
