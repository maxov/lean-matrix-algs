import Algorithms.Machine.Compilation.Compiler.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas

/-! Apply the native resource definition. Three work tapes suffice.
The tape space estimate follows from Frontier's general path bound. -/
namespace BitComplexity.Wire
open Turing Stack
noncomputable section


theorem Executes.computes {p d e n m} (h : Executes p d e n) (le : n + io d e ≤ m) :
    (compile p).ComputesInTimeAndSpace d e m (3*(m+1)) := by
  let path := MultiTapeNTM.RunPath.ofDeterministic (compile p) ((compile p).initCfg d) (n+io d e)
  have eq : path.last = done d e (emit p).Phase :=
    (MultiTapeTM.runPath_last_eq_runFrom path).trans h
  apply MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mpr
  exact ⟨path,rfl,by rw [eq]; rfl,by rw [eq]; rfl,le,
    path.space_le_mul_time_add_one.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le))⟩

theorem time {p d e l} (h : Run p d e l) :
    (compile p).ComputesInTimeAndSpace d e (ticks l + io d e)
      (3*(ticks l + io d e + 1)) := by
  obtain ⟨n,le,run⟩ := execute h
  exact run.computes (Nat.add_le_add_right le _)

end
end BitComplexity.Wire
