module

public import Computation.Memory.Frame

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

/-- Bound the destinations of a whole block, including loops. Stores
are allowed, so this gives no information about the final memory. -/
theorem registers (run : ExecWithin k p s t n) (R : Set (Fin r)) [DecidablePred (· ∈ R)]
    (check : p.ops.all fun o => (destination o).all fun i => decide (i ∈ R)) :
    Frame R Set.univ s t := by
  refine ⟨fun i hi => reg_of_untouched run i ?_,fun a ha => (ha (Set.mem_univ _)).elim⟩
  intro o ho eq
  have h := List.all_eq_true.mp check o ho
  simp [eq,hi] at h

/-- All operations must have a destination in the scratch set. This also rules out stores. -/
theorem scratch (run : ExecWithin k p s t n) (R : Set (Fin r)) [DecidablePred (· ∈ R)]
    (check : p.ops.all fun o => (destination o).any fun i => decide (i ∈ R)) :
    Frame R ∅ s t := by
  have writes (o) (ho : o ∈ p.ops) := List.all_eq_true.mp check o ho
  refine ⟨(registers run R ?_).reg,(of_no_store run ?_).mem⟩
  · apply List.all_eq_true.mpr
    intro o ho
    have h := writes o ho
    cases e : destination o <;> simp_all only [Option.any_none,Option.any_some,Option.all_some,
      Bool.false_eq_true]
  · intro a b h
    have hh := writes _ h
    simp [destination] at hh

end RAMLib.Frame
