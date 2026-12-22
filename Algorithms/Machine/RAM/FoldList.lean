module
public import Algorithms.Machine.RAM.Loop

/-! Fold a list represented by several synchronized inputs. The invariant
identifies the unprocessed suffix, so the loop need not use a contiguous
record encoding or an explicit index. -/
public section
namespace RAMLib
open Cslib.GenericRAM
variable {M : Model} {r b : ℕ} {w : M.Config} {α β : Type*}
    {body : Code M r} {c : Cond M r} {s : Data M r} {xs : List α} {a : β}

theorem foldList (step : β → α → β) (I : List α → β → Data M r → Prop)
    (guard : ∀ ys y d, I ys y d → c.eval w d = some (!ys.isEmpty))
    (run : ∀ x ys y d, I (x::ys) y d →
      ∃ u, ExecWithin w body d u b ∧ I ys (step y x) u)
    (start : I xs a s) :
    ∃ t, ExecWithin w (.loop c body) s t (xs.length*(b+2)+2) ∧
      I [] (xs.foldl step a) t := by
  induction xs generalizing a s with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨s,.loop_exit (guard _ _ _ start),start⟩
  | cons x xs ih =>
    obtain ⟨u,first,next⟩ := run _ _ _ _ start
    obtain ⟨t,tail,out⟩ := ih next
    have go := Cslib.Program.ExecWithin.loop_iter
      (I := instructionSet (M := M) w r) (t := c) (body := body) (guard _ _ _ start) first tail
    exact ⟨t,go.mono (by rw [List.length_cons,Nat.succ_mul]; omega),out⟩

end RAMLib
