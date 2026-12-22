import Algorithms.Graph.FairFlow.MaskCall

/-! The current stack base follows the identity row, all completed
rows and the blank destination. Divide by the vertex count to recover
the one-based level index. A positive-weight call has a vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b

def locateLevel : Block :=
  .seq (.op (.load 3 0)) <| .seq (.op (.const 6 (.word 2))) <|
  .seq (.op (.load 4 6)) <| .seq (.op (.alu .wordSub 5 ![16,4])) <|
  .seq (.op (.alu .wordDiv 5 ![5,3])) <| .seq (.op (.alu .wordSub 5 ![5,6])) <|
  .seq (.op (.const 6 (.word 3))) <| .seq (.op (.load 7 1)) (.op (.alu .wordSub 7 ![7,6]))

theorem locateLevel_spec {i : ℕ}
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (size : s.mem 0 = .inl n) (dir : s.mem 1 = .inl a) (start : s.mem 2 = .inl p)
    (base : s.regs 16 = .inl (p+n+n+i*n+n))
    (pos : 0 < n) (low : 3 ≤ a) (le : a ≤ p) (room : p+n+n+i*n+n < 2^w) :
    ∃ t, Exec w locateLevel s t 9 ∧ t.regs 3 = .inl n ∧ t.regs 4 = .inl p ∧
      t.regs 5 = .inl (i+1) ∧ t.regs 7 = .inl (a-3) ∧ t.mem = s.mem := by
  have diff : (p+n+n+i*n+n-p)/n-2 = i+1 := by
    rw [show p+n+n+i*n+n-p = n*(i+3) by rw [Nat.mul_add,Nat.mul_comm n i]; omega,
      Nat.mul_div_cancel_left _ pos]
    omega
  have hi : (p+n+n+i*n+n-p)/n < 2^w := (Nat.div_le_self _ _).trans_lt (by omega)
  unfold locateLevel
  refine ⟨_,thenDo 8 (exec_read zero size (Nat.two_pow_pos _) (decide_eq_true (by omega : n < 2^w))) <|
    thenDo 7 (exec_word (n := 2) (by omega)) <|
    thenDo 6 (exec_read (a := 2) (v := .inl p) rfl (by exact start) (by omega)
      (decide_eq_true (by omega : p < 2^w))) <|
    thenDo 5 (exec_wordSub (i := p+n+n+i*n+n) (j := p) (by exact base) rfl room (by omega)) <|
    thenDo 4 (exec_wordDiv (i := p+n+n+i*n+n-p) (j := n) rfl rfl (by omega) (by omega) pos) <|
    thenDo 3 (exec_wordSub (i := (p+n+n+i*n+n-p)/n) (j := 2) rfl rfl hi (by omega)) <|
    thenDo 2 (exec_word (n := 3) (by omega)) <|
    thenDo 1 (exec_read (a := 1) (v := .inl a) (by exact one) (by exact dir) (by omega)
      (decide_eq_true (by omega : a < 2^w)))
      (exec_wordSub (i := a) (j := 3) rfl rfl (by omega) low),
    rfl,rfl,congrArg Sum.inl diff,rfl,rfl⟩

end GraphAlgorithms.Congestion.Network.Traversal
