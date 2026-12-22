import Algorithms.Matrix.Sparse.Diffusion.Keys
import Algorithms.Matrix.Sparse.Diffusion.Diagonal

/-! Three consecutive length-prefixed arrays. Row and column indices
include the whole diagonal, even for isolated vertices. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}
local notation "Inv" => Source w q a A d
local notation "emit" => Record.Writer w (4 : Reg) (q+n) a Inv

def indexRow (f g : Fin z → Fin n) : Cells :=
  [.inl (z+z+n)] ++ keyCells f ++ keyCells g ++ keyCells (n := n) id

def valueRow (A : COO n n z) (d : Vec n) : Cells :=
  [.inl (z+z+n)] ++ fieldCells (normalized d A.row A.value) ++
    fieldCells (normalized d A.col A.value) ++ fieldCells (residual A d)

def cells (A : COO n n z) (d : Vec n) : Cells :=
  indexRow A.row A.col ++ indexRow A.col A.row ++ valueRow A d

theorem length (A : COO n n z) (d : Vec n) : (cells A d).length = 3*(z+z+n)+3 := by
  simp only [cells,indexRow,valueRow,keyCells,fieldCells,List.length_append,List.length_singleton,
    List.length_ofFn]
  omega

def keyRow (i j : Reg) := ((lengthWord.seq (keys i)).seq (keys j)).seq diagonalKeys
def values := ((lengthWord.seq (divideBy 15)).seq (divideBy 16)).seq diagonalValues
def write := ((keyRow 15 16).seq (keyRow 16 15)).seq values

theorem write_spec : emit write (cells A d) (30*n+94*z+81) := by
  have rows : emit (keyRow 15 16) (indexRow A.row A.col) (2+(7*z+4+1)+(7*z+4+1)+(n*6+4+1)) :=
    ((lengthWord_spec.seq rows_spec).seq cols_spec).seq diagonalKeys_spec
  have cols : emit (keyRow 16 15) (indexRow A.col A.row) (2+(7*z+4+1)+(7*z+4+1)+(n*6+4+1)) :=
    ((lengthWord_spec.seq cols_spec).seq rows_spec).seq diagonalKeys_spec
  have vals : emit values (valueRow A d) (2+(z*22+11+1)+(z*22+11+1)+(18*n+22*z+20+1)) :=
    ((lengthWord_spec.seq forward_spec).seq reverse_spec).seq diagonalValues_spec
  intro p s lo hi inv ptr
  obtain ⟨t,go,ready,cur,out,rest⟩ := ((rows.seq cols).seq vals) p s lo hi inv ptr
  exact ⟨t,go.mono (by omega),ready,cur,out,rest⟩

end MatrixAlgorithms.COO.Diffusion
