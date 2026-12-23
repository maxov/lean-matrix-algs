module
public import Algorithms.Machine.Parameters.Tactic
public import Algorithms.Machine.Randomness.Online.WordTable
public import Algorithms.Machine.Algebraic.Spill.Slice

/-! Parameterized calls to a fixed subroutine and to the online
random word generator. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Online Algebraic
variable {α : Type} {p r : ℕ} {E : Context α p} {h n b : α → ℕ}

theorem Word.runAt (base : Word E h) (c : CPU r) :
    Template E (fun x => Spill.runAt (h x) c) := by
  unfold Spill.runAt
  parameter_code
  parameter_arith

theorem Word.runSlice (base : Word E h) (c : CPU r) (ret : Fin r) :
    Template E (fun x => Spill.runSlice (h x) c ret) :=
  .seq (base.runAt c) (.fixed _)

theorem Uniform.generate (a : Fin 9 ↪ Fin r) (base : Word E h) (count : Word E n)
    (bits : Word E b) : Uniform E (fun x => WordTable.generate a (h x) (n x) (b x)) := by
  unfold WordTable.generate WordTable.args
  parameter_code

end RAMLib.Parameters
