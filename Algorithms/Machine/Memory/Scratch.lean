module

public import Algorithms.Machine.Memory.Frame

/-! Check a scratch register set on the syntax, once for the whole execution. -/
@[expose] public section
namespace RAMLib.Frame
open Cslib.GenericRAM
variable {M : Model} {r : ℕ} {k : M.Config} {p : Code M r} {n : ℕ} {s t : Data M r}

/-- A register can survive arbitrary stores. The check visits both branches
and every loop body independently of the execution time. -/
theorem saved (run : ExecWithin k p s t n) (i : Fin r)
    (check : p.ops.all (fun o => decide (destination o ≠ some i))) :
    t.regs i = s.regs i :=
  reg_of_untouched run i fun o ho => of_decide_eq_true (List.all_eq_true.mp check o ho)

/-- All operations must have a destination in the scratch set. This also rules out stores. -/
theorem scratch (run : ExecWithin k p s t n) (R : Set (Fin r)) [DecidablePred (· ∈ R)]
    (check : p.ops.all fun o => (destination o).any fun i => decide (i ∈ R)) :
    Frame R ∅ s t := by
  constructor
  · intro i hi
    apply reg_of_untouched run i
    intro o ho e
    have h := List.all_eq_true.mp check o ho
    simp [e,hi] at h
  · apply (of_no_store run _).mem
    intro a b h
    have hh := List.all_eq_true.mp check _ h
    simp [destination] at hh

end RAMLib.Frame
