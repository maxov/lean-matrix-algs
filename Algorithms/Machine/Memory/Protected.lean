module

public import Algorithms.Machine.Memory.Scratch

/-! Check all registers kept live across a block in one proof. -/
@[expose] public section
namespace RAMLib.Frame
open Cslib.GenericRAM
variable {M : Model} {r : ℕ} {k : M.Config} {p : Code M r} {n : ℕ} {s t : Data M r}

/-- Stores and branches are allowed. Each register on the list must
be absent from the destinations of the entire block. -/
theorem savedList (run : ExecWithin k p s t n) (live : List (Fin r))
    (check : live.all fun i => p.ops.all (fun o => decide (destination o ≠ some i))) :
    ∀ i ∈ live, t.regs i = s.regs i :=
  fun i hi => saved run i (List.all_eq_true.mp check i hi)

end RAMLib.Frame
