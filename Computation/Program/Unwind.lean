module
public import CslibFrontier.Computability.Program.Structured

/-! Implement a descent and its recursive return as two Frontier
loops. The induction pairs one push with one pop. The return loop
tests for an empty stack only after the outermost pop. -/
@[expose] public section
namespace RAMLib.Unwind
open Cslib.Program

variable {I : InstructionSet}

def code {Op Test : Type*} (down up : Test) (push base pop : Code Op Test) :=
  Code.seq (.loop down push) (.seq base (.loop up pop))

/-- A nested trace stops just before the final return-loop test.
Each nontrivial layer pays for both successful guards. -/
inductive Trace (I : InstructionSet) (down up : I.Test) (push base pop : Code I.Op I.Test) :
    I.Data → I.Data → ℕ → Prop
  | stop {s t n} : I.Rejects down s → ExecWithin I base s t n →
      Trace I down up push base pop s t (2+n)
  | layer {s u v t i j k} : I.Holds down s → ExecWithin I push s u i →
      Trace I down up push base pop u v j → I.Holds up v → ExecWithin I pop v t k →
      Trace I down up push base pop s t (i+j+k+4)
  | mono {s t i j} : Trace I down up push base pop s t i → i ≤ j →
      Trace I down up push base pop s t j

variable {down up : I.Test} {push base pop : Code I.Op I.Test} {s t : I.Data} {n : ℕ}

theorem Trace.unwind (run : Trace I down up push base pop s t n) :
    ∀ {z m}, ExecWithin I (.loop up pop) t z m →
      ExecWithin I (code down up push base pop) s z (n+m) := by
  induction run with
  | stop no baseRun =>
    intro z m tail
    exact ((ExecWithin.loop_exit no).seq (baseRun.seq tail)).mono (by omega)
  | mono _ le ih =>
    intro z m tail
    exact (ih tail).mono (by omega)
  | layer yes put _ more take ih =>
    intro z m tail
    obtain ⟨_,le,both⟩ := ih (ExecWithin.loop_iter more take tail)
    cases both with
    | seq enter leave =>
      exact ((ExecWithin.loop_iter yes put enter.within).seq leave.within).mono (by omega)

theorem Trace.execute (run : Trace I down up push base pop s t n) (done : I.Rejects up t) :
    ExecWithin I (code down up push base pop) s t (n+2) :=
  run.unwind (.loop_exit done)

end RAMLib.Unwind
