import Algorithms.Graph.FairFlow.Raw
import Algorithms.Graph.FairFlow.VisitMask

/-! Decode the prepared header in the register bank left by the
online program. Skip the retained-index vector to reach the graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} {b q w n m a p H endAt : ℕ} {s t : Data real 25}
local notation "K" => confidence b b

def edgeBase (p m : ℕ) := p+3+(m+1)

def decode : Code real 25 :=
  .seq (.op (.alu .wordAdd 4 ![2,1])) <| .seq (.op (.copy 12 2)) <|
  .seq (.op (.copy 10 1)) <| .seq (.op (.copy 1 3)) <| .seq (.op (.load 24 14)) <|
  .seq (.op (.alu .wordAdd 2 ![14,1])) <| .seq (.op (.load 2 2)) <|
  .seq (.op (.const 0 (.word 3))) <| .seq (.op (.alu .wordAdd 7 ![14,0])) <|
  .seq (.op (.load 0 7)) <| .seq (.op (.alu .wordAdd 7 ![7,1])) <|
  .seq (.op (.alu .wordAdd 7 ![7,0])) (.op (.const 0 (.word 0)))

structure Decoded (s : Data real 25) (p q b n m : ℕ) : Prop where
  input : Incidences.Input (view (localReg 1) s) n (q+signCount b n) (edgeBase p m)
  count : s.regs 24 = .inl b
  table : s.regs 12 = .inl q
  len : s.regs 10 = .inl (signCount b n)

theorem decode_spec (ptr : SignPointers p q (signCount b n) (view (localReg 1) s))
    (bits : s.mem p = .inl b) (size : s.mem (p+1) = .inl n) (edges : s.mem (p+3) = .inl m)
    (sep : edgeBase p m ≤ q) (fit : q+signCount b n < 2^w)
    (hb : b < 2^w) (hn : n < 2^w) :
    ∃ t, Exec w decode s t 13 ∧ Decoded t p q b n m ∧ t.mem = s.mem := by
  unfold edgeBase at sep
  unfold decode
  refine ⟨_,thenDo 12 (exec_wordAdd (u := q) (v := signCount b n) ?_ ?_ fit) <|
    thenDo 11 (exec_copy (n := q) ?_ (by omega)) <|
    thenDo 10 (exec_copy (n := signCount b n) ?_ (by omega)) <|
    thenDo 9 (exec_copy (n := 1) ?_ (by omega)) <|
    thenDo 8 (exec_read (a := p) (v := .inl b) ?_ ?_ (by omega) (decide_eq_true hb)) <|
    thenDo 7 (exec_wordAdd (u := p) (v := 1) ?_ rfl (by omega)) <|
    thenDo 6 (exec_read (a := p+1) (v := .inl n) rfl ?_ (by omega) (decide_eq_true hn)) <|
    thenDo 5 (exec_word (n := 3) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := p) (v := 3) ?_ rfl (by omega)) <|
    thenDo 3 (exec_read (a := p+3) (v := .inl m) rfl ?_ (by omega)
      (decide_eq_true (by omega : m < 2^w))) <|
    thenDo 2 (exec_wordAdd (u := p+3) (v := 1) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p+3+1) (v := m) rfl rfl (by omega))
      (exec_word (Nat.two_pow_pos _)),⟨⟨⟨rfl,rfl⟩,rfl,rfl,?_⟩,rfl,rfl,rfl⟩,rfl⟩
  all_goals
    first
    | exact ptr.signs
    | exact ptr.size
    | exact ptr.one
    | exact ptr.graph
    | exact bits
    | exact size
    | exact edges
    | rw [show edgeBase p m = p+3+1+m by unfold edgeBase; omega]; rfl

end GraphAlgorithms.Congestion.Network.Traversal
