module
public import Algorithms.Foundations.Sequence.Buckets
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Basic

/-! A keyed stack with distinct payloads computes a finite sum over
its fibre, in any insertion order. -/
public section
namespace RAMLib.Sequence.Buckets
open Finset
variable {α β M : Type} [DecidableEq α] [Fintype β] [AddCommMonoid M]
    {q : Buckets α β} {key : β → α} {active : β → Prop}

theorem Stores.sum (h : q.Stores active key) [DecidablePred active] (v : α) (f : β → M) :
    ((q v).map f).sum = ∑ i, if active i ∧ key i = v then f i else 0 := by
  classical
  have eq : (q v).toFinset = univ.filter (fun i => active i ∧ key i = v) := by
    ext i
    simp [h.mem]
  rw [← List.sum_toFinset _ (h.unique v),eq,sum_filter]

end RAMLib.Sequence.Buckets
