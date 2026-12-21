module

public import AlgorithmMath.Foundations.Program.TailRec
public import CslibFrontier.Computability.Program.Structured

/-! Tail recursion on any Frontier instruction set. The two guard
obligations are separate because a partial test may also fault. -/
public section
namespace RAMLib.TailRec
open Cslib.Program

theorem execute {I : InstructionSet} {α : Type*} (r : TailRec α)
    {test : I.Test} {body : Code I.Op I.Test} (P : α → I.Data → Prop) (cost : α → ℕ)
    (yes : ∀ a s, P a s → r.more a = true → I.Holds test s)
    (no : ∀ a s, P a s → r.more a = false → I.Rejects test s)
    (step : ∀ a s, P a s → r.more a = true →
      ∃ t, ExecWithin I body s t (cost a) ∧ P (r.next a) t)
    {a : α} {s : I.Data} (init : P a s) :
    ∃ t, ExecWithin I (.loop test body) s t (r.total (fun x => cost x + 2) a + 2) ∧
      P (r.finish a) t := by
  induction a using finish.induct r generalizing s with
  | case1 a h ih =>
    obtain ⟨u,first,ready⟩ := step a s init h
    obtain ⟨t,rest,out⟩ := ih ready
    rw [finish,dite_eq_left h,total,dite_eq_left h]
    exact ⟨t,(ExecWithin.loop_iter (yes a s init h) first rest).mono (by omega),out⟩
  | case2 a h =>
    rw [finish,dite_eq_right h,total,dite_eq_right h]
    exact ⟨s,ExecWithin.loop_exit (no a s init (Bool.eq_false_iff.mpr h)),init⟩

end RAMLib.TailRec
