module

public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured

/-!
# Arithmetic on the algebraic RAM

Each lemma describes one Frontier instruction and the exact register update. The operation
reads both operands before writing the destination, so a source can also be the destination.
-/

public section

namespace RAMLib.Algebraic

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w : ℕ} {s : Data (model K less) r} {dst a b : Fin r} {x y : K}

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

end RAMLib.Algebraic
