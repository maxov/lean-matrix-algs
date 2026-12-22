import Algorithms.Matrix.Dense.Input

/-! Row headers and the right operand of a row-wise matrix-vector product.
These blocks only locate data and leave the entire memory unchanged. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def locate : Block :=
  .seq Vector.header <| .seq (.op (.load 12 5)) <|
  .seq (.op (.alu .wordAdd 4 ![5,1])) <| .seq (.op (.alu .wordMul 6 ![12,5])) <|
  .seq (.op (.alu .wordAdd 14 ![4,6])) <| .seq (.op (.alu .wordAdd 6 ![14,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) (.op (.const 5 (.word 1)))

structure Located (a : Input) (s : D) : Prop extends Bounds s a.n where
  zero : s.regs 0 = .inl 0
  nr : s.regs 12 = .inl a.m
  left : s.regs 4 = .inl (a.n+3)
  right : s.regs 5 = .inl 1
  dest : s.regs 6 = .inl (size a+1)
  endPtr : s.regs 14 = .inl (size a)

theorem rows_le (a : Input) : a.m ≤ a.m * (a.n+1) :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The same prefix is useful when additional operands follow the matrix. -/
theorem locate_spec {w : ℕ} {s : D} (a : Input) (ptr : s.regs 0 = .inl 0)
    (len : s.mem 0 = .inl a.n) (rows : s.mem (a.n+1) = .inl a.m)
    (fit : size a+1 < 2^w) :
    ∃ t, Exec w locate s t 11 ∧ Located a t ∧ t.mem = s.mem := by
  have hm := rows_le a
  unfold size at fit
  have wide : a.n + 1 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have h := Vector.header_spec ptr len wide
  have r := exec_read (s := Vector.prepared s a.n) (addr := 5) (dst := 12) (v := .inl a.m)
    rfl (by exact rows) wide (decide_eq_true (show a.m < 2^w by omega))
  have first := exec_wordAdd (x := (Vector.prepared s a.n).set 12 (.inl a.m))
    (dst := 4) (a := 5) (b := 1) (u := a.n+1) (v := 1) rfl rfl (by omega : a.n+2 < 2^w)
  refine ⟨_, h.seq (r.seq (first.seq
    ((exec_wordMul (dst := 6) (a := 12) (b := 5) (i := a.m) (j := a.n+1)
      rfl rfl (by omega) wide (by omega)).seq
    ((exec_wordAdd (dst := 14) (a := 4) (b := 6) (u := a.n+2) (v := a.m*(a.n+1))
      rfl rfl (by omega)).seq
    ((exec_wordAdd (dst := 6) (a := 14) (b := 1) (u := size a) (v := 1) rfl rfl fit).seq
    ((exec_wordAdd (dst := 4) (a := 4) (b := 1) (u := a.n+2) (v := 1)
      rfl rfl (by omega)).seq (exec_word (dst := 5) one))))))), ?_, rfl⟩
  exact ⟨⟨rfl,rfl⟩, ptr, rfl, rfl, rfl, rfl, rfl⟩

end
end MatrixAlgorithms.Dense
