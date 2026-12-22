module
public import Algorithms.Machine.RAM.Registers

/-! Call a subroutine on a prefix of a larger register bank.
Memory is shared. Registers at or above the cutoff survive the call. -/
@[expose] public section
namespace RAMLib.Registers
open Cslib.GenericRAM
variable {r s n : ℕ} {M : Model} {k : M.Config} {x : Data M s} {y : Data M r} {c : Code M r}

def initial (h : r ≤ s) : Fin r ↪ Fin s :=
  ⟨Fin.castLE h,Fin.castLE_injective h⟩

theorem invoke (h : r ≤ s) (e : Exec k c (view (initial h) x) y n) :
    ∃ t, Exec k (rename (initial h) c) x t n ∧ view (initial h) t = y ∧
      ∀ i : Fin s, r ≤ i.val → t.regs i = x.regs i := by
  refine ⟨_,exec _ e,view_merge ..,?_⟩
  intro i hi
  apply other
  intro j eq
  have val : j.val = i.val := congrArg Fin.val eq
  omega

theorem invokeWithin (h : r ≤ s) (e : ExecWithin k c (view (initial h) x) y n) :
    ∃ t, ExecWithin k (rename (initial h) c) x t n ∧ view (initial h) t = y ∧
      ∀ i : Fin s, r ≤ i.val → t.regs i = x.regs i := by
  obtain ⟨j,le,run⟩ := e
  obtain ⟨t,ex,eq,frame⟩ := invoke h run
  exact ⟨t,⟨j,le,ex⟩,eq,frame⟩

end RAMLib.Registers
