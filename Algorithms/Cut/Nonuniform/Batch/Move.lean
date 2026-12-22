import Algorithms.Cut.Nonuniform.Batch.Layout
import Algorithms.Machine.Algebraic.Transfer

/-! Charge the address arithmetic for a nonoverlapping forward copy.
Registers 0 through 9 still hold the live Gram factorization state. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

def locate : Prog :=
  .seq (.op (.load 10 6)) <| .seq (.op (.alu .wordAdd 11 ![6,1])) <|
  .seq (.op (.alu .wordAdd 12 ![8,5])) <| .seq (.op (.alu .wordAdd 12 ![12,1])) <|
  .seq (.op (.alu .wordAdd 42 ![12,10])) <| .seq (.op (.alu .wordAdd 45 ![42,10])) <|
  .seq (.op (.copy 32 8)) <| .seq (.op (.copy 30 2)) <|
  .seq (.op (.const 28 (.word 0))) (.op (.const 29 (.word 1)))

structure Locations (s : X) (a : Input) : Prop where
  zero : s.regs 28 = .inl 0
  one : s.regs 29 = .inl 1
  dim : s.regs 30 = .inl a.n
  top : s.regs 32 = .inl (ceiling a)
  base : s.regs 42 = .inl (destination a)
  out : s.regs 45 = .inl (rows a)

theorem Locations.keep (h : Locations s a) (eq : ∀ i : Fin 48, 28 ≤ i → b.regs i = s.regs i) :
    Locations b a :=
  ⟨(eq 28 (by decide)).trans h.zero,(eq 29 (by decide)).trans h.one,
    (eq 30 (by decide)).trans h.dim,(eq 32 (by decide)).trans h.top,
    (eq 42 (by decide)).trans h.base,(eq 45 (by decide)).trans h.out⟩

theorem locate_spec (h : GramRAM.Header (view s) a.n 0) (endPtr : s.regs 8 = .inl (ceiling a))
    (head : s.mem (GramRAM.column a.n) = .inl (count a)) (fit : Fits w a) :
    ∃ b, Exec w locate s b 10 ∧ Locations b a ∧ b.regs 10 = .inl (count a) ∧
      b.regs 11 = .inl (GramRAM.column a.n+1) ∧ Frame {10,11,12,28,29,30,32,42,45} ∅ s b := by
  have le := column_le a
  have size := fit.pre
  have dim := fit.dim
  have input : s.regs 6 = .inl (GramRAM.column a.n) := h.col
  have sum : destination a + count a < 2^w := fit.pre
  have aux : ∃ b, Exec w locate s b 10 ∧ Locations b a ∧ b.regs 10 = .inl (count a) ∧
      b.regs 11 = .inl (GramRAM.column a.n+1) :=
    ⟨_,thenDo 9 (exec_read input head (by omega) (decide_eq_true (by omega : count a < 2^w))) <|
      thenDo 8 (exec_wordAdd (u := GramRAM.column a.n) (v := 1) (by exact h.col)
        (by exact h.one) (by omega)) <|
      thenDo 7 (exec_wordAdd (u := ceiling a) (v := a.n*a.n) (by exact endPtr)
        (by exact h.len) (by omega)) <|
      thenDo 6 (exec_wordAdd (u := ceiling a+a.n*a.n) (v := 1) rfl (by exact h.one) (by omega)) <|
      thenDo 5 (exec_wordAdd (u := ceiling a+a.n*a.n+1) (v := count a) rfl rfl (by omega)) <|
      thenDo 4 (exec_wordAdd (u := destination a) (v := count a) rfl rfl sum) <|
      thenDo 3 (exec_copy (n := ceiling a) (by exact endPtr) fit.top) <|
      thenDo 2 (exec_copy (n := a.n) (by exact h.dim) dim) <|
      thenDo 1 (exec_word (Nat.two_pow_pos w)) (exec_word (by omega : 1 < 2^w)),
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨b,run,out,len,src⟩ := aux
  exact ⟨_,run,out,len,src,Frame.scratch run.within _ (by decide)⟩

end SC.BatchRAM
