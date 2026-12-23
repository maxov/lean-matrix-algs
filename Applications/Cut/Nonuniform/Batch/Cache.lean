import Applications.Cut.Nonuniform.Batch.Weights

/-! Install pointers for the shared factor, capacities, demands and tape.
Only the control registers and one temporary change. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}


structure Header (s : X) (a : Input) : Prop where
  zero : s.regs 28 = .inl 0
  one : s.regs 29 = .inl 1
  dim : s.regs 30 = .inl a.n
  top : s.regs 32 = .inl (ceiling a)
  ptr : s.regs 40 = .inl (startFactor a)
  len : s.regs 41 = .inl (factor a.A).1
  cap : s.regs 42 = .inl (cap a)
  dem : s.regs 43 = .inl (dem a)
  tape : s.regs 44 = .inl (signs a)
  out : s.regs 45 = .inl (rows a)
  num : s.regs 46 = .inl a.m

def Fixed (s b : X) := ∀ i : Fin 48, 28 ≤ i → i ≤ 30 ∨ i = 32 ∨ 40 ≤ i ∧ i ≤ 46 →
    b.regs i = s.regs i

theorem Header.keep (h : Header s a) (k : Fixed s b) : Header b a :=
  ⟨(k 28 (by decide) (by decide)).trans h.zero,
    (k 29 (by decide) (by decide)).trans h.one,
    (k 30 (by decide) (by decide)).trans h.dim,
    (k 32 (by decide) (by decide)).trans h.top,
    (k 40 (by decide) (by decide)).trans h.ptr,
    (k 41 (by decide) (by decide)).trans h.len,
    (k 42 (by decide) (by decide)).trans h.cap,
    (k 43 (by decide) (by decide)).trans h.dem,
    (k 44 (by decide) (by decide)).trans h.tape,
    (k 45 (by decide) (by decide)).trans h.out,
    (k 46 (by decide) (by decide)).trans h.num⟩

structure Cache (s : X) (w : ℕ) (a : Input) : Prop where
  regs : Header s a
  fit : Fits w a
  free : low a.n ≤ startFactor a
  stored : Stored s w a
  payload : Payload s a

theorem Cache.keep (h : Cache s w a) (k : Fixed s b)
    (mat : ∀ j, low a.n ≤ j → j < ceiling a → b.mem j = s.mem j)
    (tail : ∀ j, destination a ≤ j → j < rows a → b.mem j = s.mem j) : Cache b w a :=
  ⟨h.regs.keep k,h.fit,h.free,keepFactor h.stored h.free mat,keepPayload h.payload tail⟩

def cache : Prog :=
  .seq (.op (.copy 40 8)) <| .seq (.op (.copy 41 9)) <|
  .seq (.op (.load 46 42)) <| .seq (.op (.alu .wordAdd 42 ![42,29])) <|
  .seq (.op (.alu .wordAdd 42 ![42,29])) <| .seq (.op (.alu .wordMul 10 ![30,30])) <|
  .seq (.op (.alu .wordAdd 43 ![42,10])) <| .seq (.op (.alu .wordAdd 43 ![43,29])) <|
  .seq (.op (.alu .wordAdd 44 ![43,10])) (.op (.alu .wordAdd 44 ![44,29]))

theorem cache_spec (h : Factored s w a) (fit : Fits w a) :
    ∃ b, Exec w cache s b 10 ∧ Cache b w a := by
  have small := fit.small
  have le : rows a < 2^w := (Nat.le_add_right ..).trans_lt fit.fits
  rw [rows_eq] at le
  unfold signs dem cap at le
  have loc := h.loc
  have head := (decode fit h.payload).trials
  have ptr : startFactor a < 2^w := (Nat.sub_le ..).trans_lt fit.top
  refine ⟨_,thenDo 9 (exec_copy h.ptr ptr) <|
    thenDo 8 (exec_copy (n := (factor a.A).1) (by exact h.dim) ((factor_le a).trans_lt fit.top)) <|
    thenDo 7 (exec_read (a := destination a) (by exact loc.base) head (by omega) (decide_eq_true small)) <|
    thenDo 6 (exec_wordAdd (u := destination a) (v := 1) (by exact loc.base) (by exact loc.one) (by omega)) <|
    thenDo 5 (exec_wordAdd (u := destination a+1) (v := 1) rfl (by exact loc.one) (by omega)) <|
    thenDo 4 (exec_wordMul (i := a.n) (j := a.n) (by exact loc.dim) (by exact loc.dim) fit.dim fit.dim (by omega)) <|
    thenDo 3 (exec_wordAdd (u := cap a) (v := a.n*a.n) rfl rfl (by unfold cap; omega)) <|
    thenDo 2 (exec_wordAdd (u := cap a+a.n*a.n) (v := 1) rfl (by exact loc.one) (by unfold cap; omega)) <|
    thenDo 1 (exec_wordAdd (u := dem a) (v := a.n*a.n) rfl rfl (by unfold dem cap; omega))
      (exec_wordAdd (u := dem a+a.n*a.n) (v := 1) rfl (by exact loc.one) (by unfold dem cap; omega)),
    ⟨loc.zero,loc.one,loc.dim,loc.top,rfl,rfl,rfl,rfl,rfl,loc.out,rfl⟩,
    fit,h.free,h.data.keep rfl,h.payload⟩

end SC.BatchRAM
