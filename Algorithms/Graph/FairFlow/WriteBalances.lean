import Algorithms.Graph.FairFlow.RoundWorkspace
import Algorithms.Graph.FairFlow.BalanceRows
import Algorithms.Machine.Record.Bookmark

/-! Record the boundary between the target and supply passes while
keeping the previous boundary in register 20. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {A W L C : Finset V}
    {w p q z r lo hi : ℕ} {s : D} {d : V → ℝ}
local notation "N" => Fintype.card V
local notation "base" => leafBase N (pathWidth V)
local notation "rows" => vertexOrder A
variable [Fintype E] [DecidableEq E] {G : Network V E} {j : ℕ}
local notation "L₁" => forestLayout G A
local notation "sinkData" => Extractor.balanceData L₁ (masked ((W \ C) \ L) d)
local notation "srcData" => Extractor.balanceData L₁ (leftMass (W \ C) L d)

def writeBalances : Block :=
  Algebraic.Record.bookmark 4 21 (balanceRows false) (balanceRows true)

theorem writeBalances_spec (h : BalanceColumns A W C L d p q z r s)
    (cur : s.regs 4 = .inl j) (sub : W ⊆ A)
    (md : p+A.card ≤ lo) (mx : q+A.card ≤ lo) (my : r+A.card ≤ lo) (mu : z+A.card ≤ lo)
    (low : lo ≤ j) (wide : j+(sinkData ++ srcData).length < 2^w)
    (two : 2 < 2^w) (fit : base+2*A.card < 2^w) :
    ∃ t, ExecWithin w writeBalances s t (52*A.card+7) ∧
      t.regs 21 = .inl (j+(sinkData).length) ∧
      t.regs 4 = .inl (j+(sinkData ++ srcData).length) ∧
      OutputsSlice t.mem j (sinkData ++ srcData) ∧
      ∀ i, i < j ∨ j+(sinkData ++ srcData).length ≤ i → t.mem i = s.mem i := by
  have pass (supply : Bool) := balanceRows_spec (C := C) (L := L) (d := d)
    G supply sub md mx my mu wide (by omega) two fit
  obtain ⟨t,go,_,stop,last,out,keep⟩ := (pass false).bookmark (mark := 21) (pass true)
    (by decide) (by rfl) (fun a _ v => ⟨v.one,v.len,v.active,v.cut,v.mass,v.unit,
      v.start,v.stride,v.zero,v.side,v.weights,v.mask,v.removed,v.selected⟩) wide low le_rfl h cur
  exact ⟨t,go.mono (by omega),stop,last,out,keep⟩

def switchToBalances : Block :=
  .seq (.op (.copy 20 4)) <| .seq (.op (.copy 2 21)) <|
  .seq (.op (.alu .wordSub 5 ![6,23])) <| .seq (.op (.const 7 (.word roundRegs.length))) <|
  .seq (.op (.alu .wordSub 7 ![22,7])) (.op (.alu .wordSub 7 ![7,2]))

omit [DecidableEq V] in
theorem switchToBalances_spec (n : s.regs 21 = .inl A.card)
    (size : s.regs 23 = .inl N) (cut : s.regs 6 = .inl (z+N))
    (side : s.regs 22 = .inl (p+A.card+roundRegs.length)) (ptr : s.regs 4 = .inl j)
    (sep : z+N ≤ p) (small : p+A.card+roundRegs.length ≤ j) (wide : j < 2^w) :
    ∃ t, ExecWithin w switchToBalances s t 6 ∧ t.regs 20 = .inl j ∧ t.regs 2 = .inl A.card ∧
      t.regs 5 = .inl z ∧ t.regs 7 = .inl p ∧ t.mem = s.mem := by
  have len : roundRegs.length = 15 := rfl
  unfold switchToBalances
  refine ⟨_,⟨6,le_rfl,thenDo 5 (exec_copy ptr wide) <|
    thenDo 4 (exec_copy (n := A.card) (by exact n) (by omega)) <|
    thenDo 3 (exec_wordSub (i := z+N) (j := N) (by exact cut) (by exact size)
      (by omega) (by omega)) <| thenDo 2 (exec_word (by omega : 15 < 2^w)) <|
    thenDo 1 (exec_wordSub (i := p+A.card+roundRegs.length) (j := 15) (by exact side) rfl
      (by omega) (by omega))
    (exec_wordSub (i := p+A.card+roundRegs.length-15) (j := A.card) rfl rfl (by omega) (by omega))⟩,
    rfl,rfl,congrArg Sum.inl (Nat.add_sub_cancel _ _),congrArg Sum.inl (by omega),rfl⟩

end GraphAlgorithms.Congestion.Network.Regional
