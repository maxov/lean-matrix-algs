import Algorithms.Graph.FairFlow.SelectVertices
import Algorithms.Graph.FairFlow.OpenArcs

/-! Place selected keys after the three trim columns. Keep the
label-table pointer and graph size live across the selection. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {a n k p q j z r w h d b : ℕ} {s : D}

structure ProposalStart (s : D) (a q n h j z d b : ℕ) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  size : s.regs 3 = .inl h
  table : s.regs 4 = .inl q
  levels : s.regs 5 = .inl (b+1)
  dir : s.regs 7 = .inl a
  src : s.regs 14 = .inl j
  tmp : s.regs 18 = .inl d
  cap : s.regs 22 = .inl z

abbrev TrimStart (s : D) (a q n h j z d b : ℕ) := ProposalStart s a q n h j z (d+h) b

def trimKeys (z n : ℕ) := z+3*n

def openSelection : Block :=
  .seq (.op (.copy 12 3)) <| .seq (.op (.copy 16 4)) <| .seq (.op (.copy 15 22)) <|
  .seq (.op (.alu .wordSub 6 ![18,3])) <| .seq (.op (.const 3 (.word 0))) <|
  .seq (.op (.const 11 (.rational 0))) <| .seq (.op (.const 4 (.word 3))) <|
  .seq (.op (.alu .wordMul 4 ![4,2])) <| .seq (.op (.alu .wordAdd 4 ![22,4])) (.op (.copy 13 4))

theorem TrimStart.openSelection_spec (start : TrimStart s a q n h j z d b)
    (gap : q+h ≤ d) (low : d+h ≤ z) (wide : 3 < 2^w) (fit : trimKeys z n < 2^w) :
    ∃ t, Exec w openSelection s t 10 ∧ t.mem = s.mem ∧ t.regs 12 = .inl h ∧
      t.regs 16 = .inl q ∧ t.regs 15 = .inl z ∧ t.regs 6 = .inl d ∧ t.regs 3 = .inl 0 ∧
      t.regs 11 = .inr 0 ∧ t.regs 4 = .inl (trimKeys z n) ∧ t.regs 13 = .inl (trimKeys z n) := by
  unfold trimKeys at fit
  unfold openSelection
  refine ⟨_,thenDo 9 (exec_copy start.size (by omega)) <|
    thenDo 8 (exec_copy (n := q) (by exact start.table) (by omega)) <|
    thenDo 7 (exec_copy (n := z) (by exact start.cap) (by omega)) <|
    thenDo 6 (exec_wordSub (i := d+h) (j := h) (by exact start.tmp) (by exact start.size)
      (by omega) (by omega)) <|
    thenDo 5 (exec_word (n := 0) (by omega)) <| thenDo 4 exec_zero <|
    thenDo 3 (exec_word wide) <|
    thenDo 2 (exec_wordMul (i := 3) (j := n) rfl (by exact start.len) wide (by omega) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := z) (v := 3*n) (by exact start.cap) rfl fit)
      (exec_copy (n := z+3*n) rfl fit),
    rfl,rfl,rfl,rfl,congrArg Sum.inl (Nat.add_sub_cancel _ _),rfl,rfl,rfl,rfl⟩

end GraphAlgorithms.Congestion.Network.Regional
