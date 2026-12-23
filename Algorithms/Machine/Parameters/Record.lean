module
public import Algorithms.Machine.Parameters.Template
public import Algorithms.Machine.Record.Template
public import Mathlib.Data.List.OfFn

/-! Uniform serialization of a fixed number of computed entries. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open RAMLib.Algebraic
variable {α : Type} {ι : Type*} {p r n : ℕ} {E : Context α p}

theorem Template.record (u : Record.Template ι r) (f : α → Fin n → Record.Entry ι)
    (entry : ∀ i, Template E (fun x => (f x i).compute u)) :
    Template E (fun x => u.write (List.ofFn (f x))) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero]
    exact .skip
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact .seq (.seq (entry 0) (.fixed _))
      (ih (fun x i => f x i.succ) (fun i => entry i.succ))

end RAMLib.Parameters
