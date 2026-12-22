import Algorithms.Graph.FairFlow.PruneTests
import Algorithms.Graph.FairFlow.SpokeForms

/-! Address the shared test arrays and initialize the threshold, row
selection and local scratch pointers for a full pruning scan. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {b w m n z q r k : ℕ} {s : D}

def pruneRatio (b : ℕ) : ℚ := 3 + 6 * roundConductance b * (8*(depth b : ℚ)+2)

theorem pruneRatio_eq (b : ℕ) : (pruneRatio b : ℝ) = pruneScale b := by
  simp [pruneRatio,pruneScale,threshold,roundConductance_eq]

def openPrune (b r : ℕ) : Block :=
  .seq (.op (.copy 19 14)) <| .seq (.op (.copy 23 5)) <|
  .seq (.op (.const 20 (.word r))) <| .seq (.op (.alu .wordMul 21 ![5,3])) <|
  .seq (.op (.alu .wordAdd 21 ![20,21])) <| .seq (.op (.alu .wordAdd 18 ![22,2])) <|
  .seq (.op (.alu .wordAdd 15 ![18,2])) <| .seq (.op (.alu .wordAdd 15 ![15,2])) <|
  .seq (.op (.alu .wordAdd 12 ![15,2])) <| .seq (.op (.alu .wordSub 18 ![18,1])) <|
  .seq (.op (.const 16 (.rational (pruneRatio b)))) (.op (.const 17 (.rational 1)))

theorem openPrune_spec (b : ℕ) (head : Kernel.Bounds s m) (size : s.regs 3 = .inl n)
    (levels : s.regs 5 = .inl k) (addr : s.regs 14 = .inl q) (base : s.regs 22 = .inl z)
    (pos : 0 < m) (count : k < 2^w) (low : q ≤ z) (space : z+m+m+m+m+n ≤ r)
    (room : r+k*n+k*n < 2^w) :
    ∃ t, Exec w (openPrune b r) s t 12 ∧ t.regs 19 = .inl q ∧ t.regs 23 = .inl k ∧
      t.regs 20 = .inl r ∧ t.regs 21 = .inl (r+k*n) ∧ t.regs 18 = .inl (z+m-1) ∧
      t.regs 15 = .inl (z+m+m+m) ∧ t.regs 12 = .inl (z+m+m+m+m) ∧
      t.regs 16 = .inr (pruneScale b) ∧ t.regs 17 = .inr 1 ∧ t.mem = s.mem := by
  unfold openPrune
  refine ⟨_,thenDo 11 (exec_copy addr (by omega)) <|
    thenDo 10 (exec_copy (n := k) (by exact levels) count) <|
    thenDo 9 (exec_word (by omega : r < 2^w)) <|
    thenDo 8 (exec_wordMul (i := k) (j := n) (by exact levels) (by exact size)
      count (by omega) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := r) (v := k*n) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := z) (v := m) (by exact base) (by exact head.len) (by omega)) <|
    thenDo 5 (exec_wordAdd (u := z+m) (v := m) rfl (by exact head.len) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := z+m+m) (v := m) rfl (by exact head.len) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := z+m+m+m) (v := m) rfl (by exact head.len) (by omega)) <|
    thenDo 2 (exec_wordSub (i := z+m) (j := 1) rfl (by exact head.one) (by omega) (by omega)) <|
    thenDo 1 (exec_rational w (pruneRatio b)) exec_one,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,by rw [← pruneRatio_eq]; rfl,rfl,rfl⟩

end GraphAlgorithms.Congestion.Network.Traversal
