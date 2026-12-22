module
public import Algorithms.Machine.Algebraic.Arithmetic
public import Mathlib.Data.Rat.Cast.CharZero

/-! Rational constants are available in every characteristic-zero
field. Their denominators cannot vanish in the machine model. -/
public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] {less : K → K → Option Bool}
    {r : ℕ} {s : Data (model K less) r} {dst : Fin r}

theorem exec_rational (w : ℕ) (q : ℚ) :
    Exec (M := model K less) w (.op (.const dst (.rational q))) s (s.set dst (.inr (q : K))) 1 := by
  apply Cslib.Program.Exec.op
  change (Op.const (M := model K less) dst (.rational q)).eval w s = _
  simp [Op.eval,model,constant,Data.put,admissible,q.den_ne_zero,Rat.cast_def]

end RAMLib.Algebraic
