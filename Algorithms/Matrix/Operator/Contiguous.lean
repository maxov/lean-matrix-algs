import Algorithms.Matrix.Operator.Family
import Algorithms.Matrix.RowMajor.MulVec

/-! A row-major operator with no per-row headers. The caller already
supplies both dimensions. This layout makes the contiguous matrices
produced by elimination directly callable from iterative solvers. -/
noncomputable section
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {m n p : ℕ} {s : D} {A : Dense.Mat m n}

def flatCells (A : Dense.Mat m n) : Cells := List.ofFn fun i => .inr (Dense.flat A i)

@[simp] theorem flat_length (A : Dense.Mat m n) : (flatCells A).length = m*n :=
  List.length_ofFn

theorem flat_slice : OutputsSlice s.mem p (flatCells A) ↔ Holds s p (Dense.flat A) := by
  constructor
  · intro h i
    simpa [flatCells] using h i.val (by simp [i.isLt])
  intro h i hi
  rw [flat_length] at hi
  simpa [flatCells] using h ⟨i,hi⟩

private def arrange : Block :=
  .seq (.op (.copy 6 7)) <| .seq (.op (.copy 12 2)) <|
  .seq (.op (.alu .wordMul 2 ![14,2])) (.op (.copy 13 4))

private def times : Block := .seq arrange (zeroScatter Dense.contribution)

private theorem times_spec (A : Dense.Mat m n) :
    Implements times (flatCells A) A.mulVecLin (fun _ => 4*m+m*n*14+11) := by
  intro w p q u s x h sp cells rhs
  obtain ⟨mat,vec,room⟩ := sp
  rw [flat_length] at mat
  let d := (((s.set 6 (.inl p)).set 12 (.inl n)).set 2 (.inl (m*n))).set 13 (.inl u)
  have init : Exec w arrange s d 4 := by
    unfold arrange
    refine thenDo 3 (exec_copy h.matrix (by omega)) <|
      thenDo 2 (exec_copy (n := n) (by exact h.len) (by omega)) <|
      thenDo 1 (exec_wordMul (i := m) (j := n) (by exact h.rows) (by exact h.len)
        (by omega) (by omega) (by omega))
        (exec_copy (n := u) (by exact h.dest) (by omega))
  have args : Dense.RowArgs d p q u m n :=
    ⟨⟨h.one,rfl⟩,h.dest,h.source,rfl,rfl,rfl,h.rows⟩
  obtain ⟨t,run,safe,out,_,f⟩ := Dense.apply_spec args (flat_slice.mp cells) rhs mat.le vec room
  have full : ExecWithin w times s t (4*m+m*n*14+11) :=
    (init.seq run).within.mono (by omega)
  exact ⟨_,full,AtOps.seq init.within (WritesIn.read rfl) safe,out,
    preserves full (by decide),fun j hj => f.mem j (by simp; omega)⟩

def contiguous : Family Dense.Mat where
  cells := flatCells
  inj := by
    intro m n A B eq
    exact Dense.flat_injective (funext fun i =>
      Sum.inr.inj (congrFun (List.ofFn_injective eq) i))
  action A := A.mulVecLin
  cost {m n} _ _ := 4*m+m*n*14+11
  code := times
  correct := times_spec

end MatrixAlgorithms.Operator
