module
public import Algorithms.Foundations.Recursion.Worklist
public import Algorithms.Machine.Program.Recursion

/-! Turn a per-item work bound into time for a concrete stack loop.
Only the representations of empty and nonempty lists have to implement
the guard. The credit and cost functions stay outside the machine. -/
public section
namespace RAMLib
open Cslib.Program

theorem TailRec.total_le_mul {α : Type*} (r : TailRec α) (f g : α → ℕ) (rate : ℕ)
    (le : ∀ x, r.more x = true → f x ≤ rate*g x) (x : α) :
    r.total f x ≤ rate*r.total g x := by
  induction x using TailRec.finish.induct r with
  | case1 x h ih =>
    rw [total.eq_1 r f x,total.eq_1 r g x,dite_eq_left h,dite_eq_left h,Nat.mul_add]
    exact Nat.add_le_add (le x h) ih
  | case2 x h => simp [total,h]

namespace Worklist
variable {I : InstructionSet} {α β : Type*} (w : Worklist α β)
    {test : I.Test} {body : Code I.Op I.Test}

theorem execute (P : List α → List β → I.Data → Prop) (cost units : α → ℕ) (rate : ℕ)
    (bound : ∀ a, cost a + 2 ≤ rate * units a)
    (yes : ∀ a xs ys s, P (a::xs) ys s → I.Holds test s)
    (no : ∀ ys s, P [] ys s → I.Rejects test s)
    (run : ∀ a xs ys s, P (a::xs) ys s →
      ∃ t, ExecWithin I body s t (cost a) ∧ P ((w.expand a).1 ++ xs) (ys ++ (w.expand a).2) t)
    {x : α} {s : I.Data} (init : P [x] [] s) :
    let z := w.loop.finish (start x)
    ∃ t, ExecWithin I (.loop test body) s t
        (rate*w.loop.total (charge units) (start x) + 2) ∧ P z.1 z.2 t := by
  have le := w.loop.total_le_mul (fun z => charge cost z + 2) (charge units) rate (by
    rintro ⟨_|⟨a,xs⟩,ys⟩ go
    · contradiction
    exact bound a) (start x)
  obtain ⟨t,exec,out⟩ := w.loop.execute (I := I) (test := test) (body := body)
    (fun z => P z.1 z.2) (charge cost)
    (by rintro ⟨_|⟨a,xs⟩,ys⟩ u h go; contradiction; exact yes a xs ys u h)
    (by rintro ⟨_|⟨a,xs⟩,ys⟩ u h go; exact no ys u h; contradiction)
    (by rintro ⟨_|⟨a,xs⟩,ys⟩ u h go; contradiction; exact run a xs ys u h)
    (a := start x) (s := s) init
  exact ⟨t,exec.mono (Nat.add_le_add_right le 2),out⟩

end Worklist
end RAMLib
