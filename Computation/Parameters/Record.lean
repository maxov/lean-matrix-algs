module
public import Computation.Parameters.Template
public import Computation.Record.Template
public import Computation.Record.Constants
public import Computation.Parameters.Word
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

namespace RAMLib.Algebraic.Record.Source
open RAMLib.Parameters
variable {n r : ℕ}

theorem template {α : Type} {k : ℕ} {C : Context α k} {addr : α → ℕ}
    {f : α → Fin n → Source r} (hp : Word C addr)
    (src : ∀ i, RAMLib.Parameters.Template C (fun x => fetch (f x i))) :
    RAMLib.Parameters.Template C (fun x => emit (addr x) (f x)) := by
  induction n generalizing addr with
  | zero => simp only [emit,List.ofFn_zero,write]; exact .skip
  | succ n ih =>
    simp only [emit,List.ofFn_succ,write]
    exact .seq (src 0) (.seq (.word 0 hp) (.seq (.op _)
      (ih (addr := fun x => addr x+1) (f := fun x i => f x i.succ)
        (hp.add (.const 1)) (fun i => src i.succ))))

end RAMLib.Algebraic.Record.Source
