module
public import Algorithms.Machine.Algebraic.Exchange.Invoke
public import Algorithms.Machine.Program.LoweringSize

/-! Relocating an exchange changes the address constants in each
translated instruction without changing its length. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r m : ℕ} (f : Fin 11 ↪ Fin m)

theorem call_size_eq (p q k a b d : ℕ) (c : Code (model K less) r) :
    (call f p q k c).size = (call f a b d c).size := by
  rw [call,call,Registers.size,Registers.size]
  apply Lowering.size_eq
  · intro op
    cases op <;> rfl
  exact fun _ => rfl

end RAMLib.Algebraic.Exchange
