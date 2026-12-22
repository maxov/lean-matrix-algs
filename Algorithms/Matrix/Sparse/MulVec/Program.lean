import Algorithms.Matrix.Sparse.MulVec.Kernel
import Algorithms.Matrix.Sparse.Layout

/-! Allocate the output and compose setup with the sparse kernel. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {s : D} {w z : ℕ}

def setup : Block :=
  .seq prepare <|
  .seq (.op (.alu .wordAdd 4 ![16,1])) <| .seq (.op (.alu .wordAdd 13 ![16,1]))
  (.op (.store 16 14))

def program : Block := .seq setup product

end
end MatrixAlgorithms.COO
