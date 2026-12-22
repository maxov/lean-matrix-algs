module
public import Algorithms.Machine.Algebraic.Journal.State
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Scan

/-! Reverse only the recorded stores. This costs seven instructions
per entry and leaves all cells outside the protected range intact. -/
@[expose] public section
namespace RAMLib.Algebraic.Journal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} {w lo hi base n : ℕ} {initial mem other : ℕ → ℕ ⊕ K}
variable [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {s t : Data (model K less) 10}

def pop : Code M 10 :=
  .seq (.op (.alu .wordSub 6 ![6,7])) <| .seq (.op (.load 4 6)) <|
  .seq (.op (.alu .wordSub 6 ![6,7])) <| .seq (.op (.load 3 6)) (.op (.store 3 4))

def restore : Code M 10 := .loop (belowLength 8 6) pop

theorem pop_spec {a i : ℕ} {x : ℕ ⊕ K} (atTop : s.regs 6 = .inl (a+2))
    (one : s.regs 7 = .inl 1) (endAt : s.regs 8 = .inl base)
    (ptr : s.mem a = .inl i) (old : s.mem (a+1) = x)
    (fit : a+2 < 2^w) (bound : i < 2^w) (valid : admissible w x = true) :
    ∃ t, Exec w pop s t 5 ∧ t.regs 6 = .inl a ∧ t.regs 7 = .inl 1 ∧ t.regs 8 = .inl base ∧
      t.mem = Function.update s.mem i x := by
  let u := (((s.set 6 (.inl (a+1))).set 4 x).set 6 (.inl a)).set 3 (.inl i)
  have last := Exec.store (k := w) (x := u) (addr := 3) (src := 4) (a := i)
    (by simp [u,Data.set,address,bound]) (by exact valid)
  unfold pop
  refine ⟨_,thenDo 4 (exec_wordSub atTop one fit (by omega)) <|
    thenDo 3 (exec_read (a := a+1) rfl old (by omega) valid) <|
    thenDo 2 (exec_wordSub (i := a+1) (j := 1) rfl (by exact one) (by omega) (by omega)) <|
    thenDo 1 (exec_read (a := a) rfl ptr (by omega) (decide_eq_true bound)) last,
    rfl,one,endAt,rfl⟩

theorem Saved.restore (h : Saved w lo hi base initial n s.mem)
    (ptr : s.regs 6 = .inl (base+2*n)) (one : s.regs 7 = .inl 1) (start : s.regs 8 = .inl base)
    (fit : base+2*n < 2^w) (bound : hi ≤ base) :
    ∃ t, ExecWithin w Journal.restore s t (n*7+2) ∧
      (∀ j, lo ≤ j → j < hi → t.mem j = initial j) ∧
      ∀ j, j < lo ∨ hi ≤ j → t.mem j = s.mem j := by
  have guard := wordLt_eval (by omega : base < 2^w) fit start ptr
  induction n generalizing s with
  | zero =>
    exact ⟨s,.loop_exit (guard.trans (by simp)),h,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i,x,l,u,valid,addr,val,rem⟩ := h
    rw [Nat.mul_succ,← Nat.add_assoc] at ptr
    obtain ⟨m,go,next,unit,b,eq⟩ := pop_spec ptr one start addr val (by omega) (by omega) valid
    obtain ⟨t,⟨k,le,run⟩,out,safe⟩ := ih (by rwa [eq]) next unit b (by omega)
      (wordLt_eval (by omega) (by omega) b next)
    refine ⟨t,⟨_,?_,.loop_iter (guard.trans (congrArg some (decide_eq_true (by omega)))) go run⟩,
      out,fun j hj => (safe j hj).trans ?_⟩
    · omega
    rw [eq,Function.update_of_ne (by omega : j ≠ i)]

end RAMLib.Algebraic.Journal
