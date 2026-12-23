import Algorithms.Laplacian.Schur.Machine.Request
import Algorithms.Matrix.Core.Copy

/-!
# Preparing the network solve

Read the dimension, construct the preconditioner, slide the original
matrix back three cells, and fill the newly opened gaps with solver
controls. The initial vectors stay in their original locations.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

namespace Request
variable {w n : ℕ} {s : D} (u : Request)

private def locate : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.load 14 0)) <|
  .seq (.op (.alu .wordMul 2 ![14,14])) <| .seq (.op (.alu .wordAdd 6 ![14,14])) <|
  .seq (.op (.const 9 (.word 6))) (.op (.alu .wordAdd 6 ![6,9]))

private def slide : Block :=
  .seq (.op (.const 8 (.word 3))) <| .seq (.op (.alu .wordSub 4 ![6,8])) (Kernel.copy 6)

private def literals (a b : ℚ) : Block :=
  .seq (.op (.const 8 (.rational a))) (.op (.const 9 (.rational b)))

private def interval : Block :=
  .seq (.op (.const 9 (.word 2))) <|
    .branch (belowLength 14 9) (literals 1 1) (literals (2/3) (8/3))

private def headers : Block :=
  .seq (.op (.alu .wordSub 5 ![4,1])) <| .seq (.op (.load 7 5)) <|
  .seq (Record.emit 5 1 [2]) <| .seq (.op (.alu .wordAdd 5 ![4,2])) <|
  .seq interval <| .seq (Record.emit 5 1 [8,0,2]) <|
  .seq (.op (.alu .wordAdd 5 ![5,2])) (Record.emit 5 1 [9,7])

def prepare : Block := .seq locate <| .seq materialize (.seq slide headers)

def prepTime (n : ℕ) := 224*n^3+7*n^2+48

private theorem unpack (src : OutputsSlice s.mem 0 (enc.encode u)) :
    OutputsSlice s.mem 0 u.vectors ∧ s.mem 0 = .inl u.n ∧
      s.mem (before u.n) = .inr u.ε ∧ Holds s (origin u.n) (Dense.flat u.A) := by
  rw [layout] at src
  obtain ⟨vec,r⟩ := splitCells src
  rw [vectors_length,zero_add,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons,
    outputsSlice_cons,flat_slice] at r
  refine ⟨vec,?_,r.1,r.2.2.2.2⟩
  exact (vector_slice.mp (splitCells vec).1).1

private theorem pack (vec : OutputsSlice s.mem 0 u.vectors)
    (len : s.mem (before u.n) = .inl (u.n*u.n))
    (a : Holds s (matrix u.n) (Dense.flat u.A))
    (ctrl : OutputsSlice s.mem (middle u.n) (controls u.n))
    (c : Holds s (aux u.n) (Dense.flat (Halving.dense u.A)))
    (tol : OutputsSlice s.mem (final u.n) u.criteria) : OutputsSlice s.mem 0 u.prepared := by
  rw [staged]
  apply joinSlices vec
  rw [vectors_length,zero_add,outputsSlice_cons]
  refine ⟨len,joinSlices (flat_slice.mpr a) ?_⟩
  rw [flat_length]
  apply joinSlices ctrl
  rw [show (controls u.n).length = 3 by rfl,(capacity u.n).2.2.2.2.1]
  apply joinSlices (flat_slice.mpr c)
  rw [flat_length]
  exact tol

end Request
end GraphAlgorithms.Schur.Machine
