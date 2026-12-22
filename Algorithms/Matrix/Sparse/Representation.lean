import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Matrix.Sparse.MulVec.Theory

/-! Shared array representation and pointer invariants for coordinate storage. -/

namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Matrix
noncomputable section

variable {m n z w r c v q p : ℕ} {s : D} {A : COO m n z} {x : Vec n}

structure Arrays (s : D) (r c v : ℕ) (A : COO m n z) : Prop where
  row : Indices s r A.row
  col : Indices s c A.col
  weight : Holds s v A.value

/-- A transpose view only exchanges the roles of the two index arrays. -/
theorem Arrays.swap (h : Arrays s r c v A) : Arrays s c r v A.swap :=
  ⟨h.col, h.row, h.weight⟩

/-- Register 4 is the destination. Registers 7, 5 and 6 point at the rows,
columns and weights, and register 12 points at the right operand. -/
structure Pointers (s : D) (z r c v q p : ℕ) : Prop extends Bounds s z where
  rows : s.regs 7 = .inl r
  cols : s.regs 5 = .inl c
  weights : s.regs 6 = .inl v
  vec : s.regs 12 = .inl q
  dest : s.regs 4 = .inl p

theorem Pointers.keep {d : D} (ptr : Pointers s z r c v q p) (keep : Keep s d) :
    Pointers d z r c v q p :=
  ⟨⟨(keep 1 (by decide)).trans ptr.one,(keep 2 (by decide)).trans ptr.len⟩,
    (keep 7 (by decide)).trans ptr.rows,(keep 5 (by decide)).trans ptr.cols,
    (keep 6 (by decide)).trans ptr.weights,(keep 12 (by decide)).trans ptr.vec,
    (keep 4 (by decide)).trans ptr.dest⟩

theorem Arrays.keep {d : D} {len : ℕ} (mat : Arrays s r c v A)
    (rest : Outside s d p len) (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p) :
    Arrays d r c v A :=
  ⟨fun i => (rest _ (by omega)).trans (mat.row i),
   fun i => (rest _ (by omega)).trans (mat.col i),
   fun i => (rest _ (by omega)).trans (mat.weight i)⟩

end
end MatrixAlgorithms.COO
