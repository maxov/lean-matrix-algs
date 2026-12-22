import Algorithms.Graph.FairFlow.HeaderTemplate
import Algorithms.Foundations.Arithmetic.BitWidth
import Algorithms.Machine.IntegerSearch.Clog

/-! Compute the remaining layout parameters from the three runtime
counts. Registers 9 and 10 become scratch for the record writer. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance
variable {n m k w p : ℕ} {s : Data real 11}

def writer : Record.Template Parameter 11 where
  ptr := 8
  one := 1
  acc := 9
  tmp := 10
  src
    | .vertices => 2
    | .edges => 3
    | .levelCount => 4
    | .memberships => 5
    | .pageSize => 6
    | .bits => 7
  distinct := by decide
  free i := by cases i <;> decide

def counts : Code real 11 :=
  .seq (.op (.alu .wordMul 5 ![4,2])) <| .seq (.op (.alu .wordAdd 6 ![5,3])) <|
  .seq (.op (.const 9 (.word 8))) <| .seq (.op (.alu .wordMul 6 ![9,6])) <|
  .seq (.op (.const 9 (.word 4))) <| .seq (.op (.alu .wordAdd 6 ![6,9])) <|
  .seq (.op (.alu .wordAdd 9 ![5,5])) (.op (.alu .wordAdd 9 ![9,1]))

structure Counts (s : Data real 11) (n m k : ℕ) : Prop where
  one : s.regs 1 = .inl 1
  vertices : s.regs 2 = .inl n
  edges : s.regs 3 = .inl m
  levels : s.regs 4 = .inl k

theorem layout_fit (pos : 0 < n) (len : 0 < k) (room : 64+32*pitch n m k < 2^w) :
    ∀ i, parameters n m k i < 2^w := by
  have := Nat.le_mul_of_pos_left n len
  have := Nat.le_mul_of_pos_right k pos
  have := Nat.log2_le_self (k*n*2)
  unfold pitch stride records at room
  intro i
  cases i <;> simp only [parameters,pitch,stride,records,orderDepth] <;> omega

theorem counts_spec (h : Counts s n m k) (pos : 0 < n) (len : 0 < k)
    (room : 64+32*pitch n m k < 2^w) :
    ∃ t, Exec w counts s t 8 ∧ t.regs 9 = .inl (k*n*2+1) ∧
      (∀ i, i ≠ Parameter.bits → t.regs (writer.src i) = .inl (parameters n m k i)) ∧
      Frame {5,6,9} ∅ s t := by
  have fit := layout_fit pos len room
  unfold pitch stride records at room
  let t := (((((((s.set 5 (.inl (k*n))).set 6 (.inl (k*n+m))).set 9 (.inl 8)).set 6
    (.inl (8*(k*n+m)))).set 9 (.inl 4)).set 6 (.inl (pitch n m k))).set 9
    (.inl (k*n+k*n))).set 9 (.inl (k*n+k*n+1))
  have run : Exec w counts s t 8 := by
    unfold counts
    refine thenDo 7 (exec_wordMul h.levels h.vertices (fit .levelCount) (fit .vertices)
      (fit .memberships)) <| thenDo 6 (exec_wordAdd (u := k*n) (v := m) rfl
      (by exact h.edges) (by omega)) <| thenDo 5 (exec_word (by omega : 8 < 2^w)) <|
      thenDo 4 (exec_wordMul (i := 8) (j := k*n+m) rfl rfl (by omega) (by omega) (by omega)) <|
      thenDo 3 (exec_word (by omega : 4 < 2^w)) <|
      thenDo 2 (exec_wordAdd (u := 8*(k*n+m)) (v := 4) rfl rfl (fit .pageSize)) <|
      thenDo 1 (exec_wordAdd (u := k*n) (v := k*n) rfl rfl (by omega)) <|
      exec_wordAdd (u := k*n+k*n) (v := 1) rfl (by exact h.one) (by omega)
  refine ⟨t,run,by rw [Nat.mul_two]; rfl,?_,?_,fun _ _ => rfl⟩
  · intro i hi
    cases i
    · exact h.vertices
    · exact h.edges
    · exact h.levels
    · rfl
    · rfl
    exact (hi rfl).elim
  intro j hj
  simp at hj
  simp [t,Data.set,hj]

end GraphAlgorithms.Congestion.Network.LevelOrder
