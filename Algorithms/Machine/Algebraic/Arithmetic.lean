module

public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured
public import Algorithms.Machine.Memory.Frame

/-!
# Arithmetic on the algebraic RAM

Each lemma describes one Frontier instruction and the exact register update. The operation
reads both operands before writing the destination, so a source can also be the destination.
-/

@[expose] public section

namespace RAMLib.Algebraic

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w : ℕ} {s : Data (model K less) r} {dst a b : Fin r} {x y : K}

/-- Copy a fitting address or counter without arithmetic. -/
theorem exec_copy {n : ℕ} (h : s.regs a = .inl n) (fit : n < 2^w) :
    Exec (M := model K less) w (.op (.copy dst a)) s (s.set dst (.inl n)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.copy (M := model K less) dst a).eval w s = _
  simp [Op.eval, model, Data.move, h, admissible, fit]

/-- Load a word constant that fits at the current width. -/
theorem exec_word {n : ℕ} (fit : n < 2 ^ w) :
    Exec (M := model K less) w (.op (.const dst (.word n))) s (s.set dst (.inl n)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.const (M := model K less) dst (.word n)).eval w s = _
  simp [Op.eval, model, constant, Data.put, admissible, fit]

/-- The rational literal zero is valid in every field. -/
theorem exec_zero :
    Exec (M := model K less) w (.op (.const dst (.rational 0))) s (s.set dst (.inr 0)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.const (M := model K less) dst (.rational 0)).eval w s = _
  simp [Op.eval, model, constant, Data.put, admissible]

/-- Subtract only after proving that the word cannot underflow. -/
theorem exec_wordSub {i j : ℕ} (ha : s.regs a = .inl i) (hb : s.regs b = .inl j)
    (hi : i < 2 ^ w) (le : j ≤ i) :
    Exec (M := model K less) w (.op (.alu .wordSub dst ![a, b])) s (s.set dst (.inl (i-j))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .wordSub dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb, hi, le,
    le.trans_lt hi, (Nat.sub_le i j).trans_lt hi]

/-- Multiplication needs separate bounds on the inputs, since one factor may be zero. -/
theorem exec_wordMul {i j : ℕ} (ha : s.regs a = .inl i) (hb : s.regs b = .inl j)
    (hi : i < 2 ^ w) (hj : j < 2 ^ w) (fit : i * j < 2 ^ w) :
    Exec (M := model K less) w (.op (.alu .wordMul dst ![a, b])) s (s.set dst (.inl (i * j))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .wordMul dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb, hi, hj, fit]

/-- Integer division requires a positive divisor, including for word-valued indices. -/
theorem exec_wordDiv {i j : ℕ} (ha : s.regs a = .inl i) (hb : s.regs b = .inl j)
    (hi : i < 2 ^ w) (hj : j < 2 ^ w) (pos : 0 < j) :
    Exec (M := model K less) w (.op (.alu .wordDiv dst ![a, b])) s (s.set dst (.inl (i / j))) 1 := by
  have fit := (Nat.div_le_self i j).trans_lt hi
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .wordDiv dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb, hi, hj, fit, pos.ne']

/-- Remainder requires a positive divisor, including for word-valued indices. -/
theorem exec_wordMod {i j : ℕ} (ha : s.regs a = .inl i) (hb : s.regs b = .inl j)
    (hi : i < 2 ^ w) (hj : j < 2 ^ w) (pos : 0 < j) :
    Exec (M := model K less) w (.op (.alu .wordMod dst ![a, b])) s (s.set dst (.inl (i % j))) 1 := by
  have fit := (Nat.mod_lt i pos).trans hj
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .wordMod dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb, hi, hj, fit, pos.ne']

/-- Convert a checked word to a field element. -/
theorem exec_toField {i : ℕ} (ha : s.regs a = .inl i) (fit : i < 2^w) :
    Exec (M := model K less) w (.op (.alu .toField dst ![a])) s (s.set dst (.inr i)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .toField dst ![a]).eval w s = _
  simp [Op.eval,model,evalOp,admissible,Data.put,ha,fit]

theorem exec_neg (ha : s.regs a = .inr x) :
    Exec (M := model K less) w (.op (.alu .neg dst ![a])) s (s.set dst (.inr (-x))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .neg dst ![a]).eval w s = _
  simp [Op.eval,model,evalOp,admissible,Data.put,ha]

/-- Add two field registers. -/
theorem exec_add (ha : s.regs a = .inr x) (hb : s.regs b = .inr y) :
    Exec (M := model K less) w (.op (.alu .add dst ![a, b])) s (s.set dst (.inr (x + y))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .add dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb]

/-- Subtract two field registers. -/
theorem exec_sub (ha : s.regs a = .inr x) (hb : s.regs b = .inr y) :
    Exec (M := model K less) w (.op (.alu .sub dst ![a, b])) s (s.set dst (.inr (x - y))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .sub dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb]

/-- Multiply two field registers. -/
theorem exec_mul (ha : s.regs a = .inr x) (hb : s.regs b = .inr y) :
    Exec (M := model K less) w (.op (.alu .mul dst ![a, b])) s (s.set dst (.inr (x * y))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .mul dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb]

/-- Division faults at zero on Frontier's machine. -/
theorem exec_div (ha : s.regs a = .inr x) (hb : s.regs b = .inr y) (hy : y ≠ 0) :
    Exec (M := model K less) w (.op (.alu .div dst ![a, b])) s (s.set dst (.inr (x / y))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.alu (M := model K less) .div dst ![a, b]).eval w s = _
  simp [Op.eval, model, evalOp, admissible, Data.put, Fin.forall_fin_two, ha, hb, hy]

theorem exec_one :
    Exec (M := model K less) w (.op (.const dst (.rational 1))) s (s.set dst (.inr 1)) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.const (M := model K less) dst (.rational 1)).eval w s = _
  simp [Op.eval, model, constant, Data.put, admissible]

/-- Compute Mathlib's total field quotient in register a. The flag is one
exactly when the divisor is zero. Neither branch can fault on division. -/
def checkedDiv (a b flag : Fin r) : Code (model K less) r :=
  .seq (.op (.const flag (.rational 0))) <| .branch (.test .eq ![b,flag])
    (.seq (.op (.const a (.rational 0))) (.op (.const flag (.rational 1))))
    (.op (.alu .div a ![a,b]))

theorem checkedDiv_spec {flag : Fin r} (w : ℕ) (ha : s.regs a = .inr x)
    (hb : s.regs b = .inr y) (na : a ≠ flag) (nb : b ≠ flag) :
    ∃ t, Exec w (checkedDiv a b flag) s t 4 ∧ t.regs a = .inr (x / y) ∧
      t.regs flag = .inr (if y = 0 then 1 else 0) ∧ Frame {a,flag} ∅ s t := by
  let d := s.set flag (.inr 0)
  have test : (Cond.test (M := model K less) .eq ![b,flag]).eval w d =
      some (decide (y = 0)) := by
    simp [Cond.eval, model, admissible, evalTest, Fin.forall_fin_two, d, Data.set, nb, hb]
  by_cases h : y = 0
  · refine ⟨(d.set a (.inr 0)).set flag (.inr 1),
      exec_zero.seq (.branch_pos (n := 2) (test.trans (by simp [h])) (exec_zero.seq exec_one)),
      by simp [Data.set,na,h],by simp [Data.set,h],?_,fun _ _ => rfl⟩
    intro i hi
    simp at hi
    simp [d,Data.set,hi]
  · have divide := exec_div (s := d) (a := a) (b := b) (dst := a) (w := w)
      (x := x) (y := y) (by simp [d,Data.set,na,ha]) (by simp [d,Data.set,nb,hb]) h
    refine ⟨_,exec_zero.seq (.branch_neg (n := 1) (test.trans (by simp [h])) divide),
      by simp [Data.set],by simp [d,Data.set,na.symm,h],?_,fun _ _ => rfl⟩
    intro i hi
    simp at hi
    simp [d,Data.set,hi]

end RAMLib.Algebraic
