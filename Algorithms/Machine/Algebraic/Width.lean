module

public import Algorithms.Machine.Algebraic.Function
import Mathlib.Data.Nat.Find

/-! Successful algebraic RAM executions persist at wider word sizes.
The converse can fail on a faulting address, test or arithmetic result.
This gives a uniform choice of answer even for relational specifications. -/

public section
namespace RAMLib
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w v b : ℕ} {s t : Data (model K less) r} {p : Code (model K less) r}

namespace Algebraic

omit [Field K] [DecidableEq K] in
theorem wider {x : ℕ ⊕ K} (le : w ≤ v) (h : admissible w x = true) :
    admissible v x = true := by
  cases x with
  | inl i => exact decide_eq_true ((of_decide_eq_true h).trans_le (Nat.pow_le_pow_right (by decide) le))
  | inr => rfl

omit [Field K] [DecidableEq K] in
private theorem addr_wider {x : ℕ ⊕ K} {j : ℕ} (le : w ≤ v) (h : address w x = some j) :
    address v x = some j := by
  cases x with
  | inl i =>
    simp [address] at h ⊢
    exact ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) le),h.2⟩
  | inr => contradiction

private theorem test_wider {c : Cond (model K less) r} {result : Bool}
    (le : w ≤ v) (h : c.eval w s = some result) : c.eval v s = some result := by
  cases c
  simp only [Cond.eval,model,Option.ite_none_right_eq_some] at h ⊢
  exact ⟨fun i => wider le (h.1 i), h.2⟩

private theorem op_wider {o : Op (model K less) r} (le : w ≤ v)
    (h : o.eval w s = some t) : o.eval v s = some t := by
  cases o <;> simp only [Op.eval,model,Data.put,Data.move,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at h ⊢
  · obtain ⟨a,eq,ok,rfl⟩ := h
    exact ⟨a,eq,wider le ok,rfl⟩
  · exact ⟨wider le h.1,h.2⟩
  · obtain ⟨a,⟨all,eq⟩,ok,rfl⟩ := h
    exact ⟨a,⟨fun i => wider le (all i),eq⟩,wider le ok,rfl⟩
  · obtain ⟨a,eq,ok,rfl⟩ := h
    exact ⟨a,addr_wider le eq,wider le ok,rfl⟩
  · obtain ⟨a,eq,ok,rfl⟩ := h
    exact ⟨a,addr_wider le eq,wider le ok,rfl⟩

/-- Increasing the width preserves the final store, registers and exact cost. -/
theorem widen (le : w ≤ v) (h : Exec w p s t b) : Exec v p s t b := by
  refine @Cslib.Program.Exec.rec (instructionSet (M := model K less) w r)
    (fun c x y n _ => Exec v c x y n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p s t b h
  · exact fun {_} => .skip
  · exact fun {_ _ _} a => .op (op_wider le a)
  · exact fun {_ _ _ _ _ _ _} _ _ x y => .seq x y
  · exact fun {_ _ _ _ _ _} a _ x => .branch_pos (test_wider le a) x
  · exact fun {_ _ _ _ _ _} a _ x => .branch_neg (test_wider le a) x
  · exact fun {_ _ _} a => .loop_exit (test_wider le a)
  · exact fun {_ _ _ _ _ _ _} a _ _ x y => .loop_iter (test_wider le a) x y
  · exact fun {_ _ _} a => .loopUntil_exit (test_wider le a)
  · exact fun {_ _ _ _ _ _ _} a _ _ x y => .loopUntil_iter (test_wider le a) x y

theorem slice_widen {β : Type*} {enc : ValueEncoding (model K less) β} {ret : Fin r} {y : β}
    (le : w ≤ v) (h : slice ret enc w y t) : slice ret enc v y t := by
  obtain ⟨ptr,reg,fit,extent,cells,valid⟩ := h
  have bound : 2^w ≤ (2:ℕ)^v := Nat.pow_le_pow_right (by decide) le
  exact ⟨ptr,reg,fit.trans_le bound,extent.trans bound,cells,fun a ha => wider le (valid a ha)⟩

end Algebraic

/-- A program may produce any valid answer. For a fixed initial state, the
answer at the least allowed width works at all larger widths. -/
theorem Solves.of_runs {α β : Type*} {A : Rep (model K less) r α}
    {enc : ValueEncoding (model K less) β} {ret : Fin r}
    {valid : α → Prop} {R : α → β → Prop} {T : α → ℕ}
    {F : Data (model K less) r → Data (model K less) r → Prop}
    (start : ∀ a, valid a → ∃ w s, A w a s)
    (unique : ∀ a w v s t, A w a s → A v a t → s = t)
    (run : ∀ a, valid a → ∀ w s, A w a s → ∃ y t,
      R a y ∧ ExecWithin w p s t (T a) ∧ Algebraic.slice ret enc w y t ∧ F s t) :
    Solves p A (Algebraic.slice ret enc) valid R T F := by
  classical
  intro a ha
  obtain ⟨s,h⟩ := Nat.find_spec (start a ha)
  obtain ⟨y,t,ok,⟨n,le,exec⟩,out,rest⟩ := run a ha _ s h
  refine ⟨y,ok,?_⟩
  intro w d entry
  obtain rfl := unique _ _ _ _ _ h entry
  have hw := Nat.find_min' (start a ha) (show ∃ s, A w a s from ⟨_,entry⟩)
  exact ⟨_,⟨_,le,Algebraic.widen hw exec⟩,Algebraic.slice_widen hw out,rest⟩

end RAMLib
