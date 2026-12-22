import Algorithms.Graph.FairFlow.FlowColumns

/-! The ordinary arc count is the distance from the base to the
end of the interleaved triples divided by their stride. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w n p q a i k z r : ℕ} {s : D} {d x y u : ℝ}

def setFlowInputs (a k o : ℕ) (scale : ℚ) : Block :=
  .seq (.op (.const 18 (.word 3))) <| .seq (wordIndex 4 19 18) <|
  .seq (.op (.copy 2 4)) <| .seq (.op (.const 4 (.word o))) <|
  .seq (.op (.copy 5 19)) <| .seq (.op (.copy 6 3)) <|
  .seq (.op (.const 8 (.rational 1))) <| .seq (.op (.const 9 (.word a))) <|
  .seq (.op (.const 10 (.word 2))) <| .seq (.op (.const 11 (.rational 0))) <|
  .seq (.op (.const 17 (.word k))) <| .seq (.op (.const 20 (.rational scale))) (.op (.copy 23 12))

theorem setFlowInputs_spec {o : ℕ} (scale : ℚ) (cur : s.regs 4 = .inl (r+3*i))
    (src : s.regs 19 = .inl r) (cut : s.regs 3 = .inl q) (size : s.regs 12 = .inl n)
    (le : q ≤ r) (fit : r+3*i < 2^w) (wide : n+3 < 2^w)
    (space : o < 2^w) (leaf : a < 2^w) (node : k < 2^w) :
    ∃ t, ExecWithin w (setFlowInputs a k o scale) s t 14 ∧
      t.regs 2 = .inl i ∧ t.regs 4 = .inl o ∧ t.regs 5 = .inl r ∧
      t.regs 6 = .inl q ∧ t.regs 8 = .inr 1 ∧ t.regs 9 = .inl a ∧
      t.regs 10 = .inl 2 ∧ t.regs 11 = .inr 0 ∧ t.regs 17 = .inl k ∧
      t.regs 18 = .inl 3 ∧ t.regs 20 = .inr (scale : ℝ) ∧ t.regs 23 = .inl n ∧
      t.mem = s.mem := by
  unfold setFlowInputs
  refine ⟨_,⟨14,le_rfl,thenDo 13 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 11 (exec_wordIndex (i := i) (d := 3) (p := r) cur src rfl (by decide) fit
      (by omega) (by decide)) <|
    thenDo 10 (exec_copy (n := i) rfl (by omega)) <| thenDo 9 (exec_word space) <|
    thenDo 8 (exec_copy (n := r) (by exact src) (by omega)) <|
    thenDo 7 (exec_copy (n := q) (by exact cut) (by omega)) <|
    thenDo 6 (exec_rational w 1) <| thenDo 5 (exec_word leaf) <|
    thenDo 4 (exec_word (by omega : 2 < 2^w)) <| thenDo 3 exec_zero <|
    thenDo 2 (exec_word node) <| thenDo 1 (exec_rational w scale)
      (exec_copy (n := n) (by exact size) (by omega))⟩,
    rfl,rfl,rfl,rfl,congrArg Sum.inr Rat.cast_one,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end GraphAlgorithms.Congestion.Network.Regional
