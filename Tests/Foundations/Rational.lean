module
import Algorithms.Machine.Rational.Transfer
import Algorithms.Machine.Algebraic.Arithmetic

/-! Raw field division faults at zero. The checked operation returns
zero and raises its exception flag on both interpretations. -/
namespace RAMLib.Algebraic.Rational
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

private def zeroDenominator : Data (ordered ℚ) 3 :=
  ⟨![.inr (1/2),.inr 0,.inl 0],fun _ => .inl 0⟩

example (w : ℕ) : (Op.alu (M := real) .div 0 ![0,1]).eval w (data zeroDenominator) = none := by
  rw [eval_lower]
  simp [op,Op.eval,ordered,model,evalOp,admissible,zeroDenominator,Fin.forall_fin_two]

example (w : ℕ) : ∃ t, Exec w (checkedDiv 0 1 2) zeroDenominator t 4 ∧
    Exec (M := real) w (checkedDiv 0 1 2) (data zeroDenominator) (data t) 4 ∧
    (data t).regs 0 = .inr 0 ∧ (data t).regs 2 = .inr 1 := by
  obtain ⟨t,run,x,b,_⟩ := checkedDiv_spec (s := zeroDenominator) (a := 0) (b := 1)
    (flag := 2) (x := 1/2) (y := 0) w rfl rfl (by decide) (by decide)
  exact ⟨_,run,exec run,by simp [x,value],by simp [b,value]⟩

example : step (M := real) 1 [.jump 2] (state ⟨0,zeroDenominator⟩) = .fault := by
  rw [agreement]
  rfl

end
end RAMLib.Algebraic.Rational
