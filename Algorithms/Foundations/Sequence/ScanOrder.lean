module
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.OfFn

/-! Turn a duplicate-free enumeration of a finite set into its physical
numbering. Read a column in that numbering by mapping the original scan. -/
@[expose] public section
namespace RAMLib.Sequence
variable {α β : Type*} {S : Finset α} {xs : List α}

structure Enumerates (S : Finset α) (xs : List α) : Prop where
  nodup : xs.Nodup
  mem : ∀ x, x ∈ xs ↔ x ∈ S

theorem nodup_sum {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.map Sum.inl ++ ys.map Sum.inr : List (α ⊕ β)).Nodup := by
  rw [List.nodup_append]
  refine ⟨hx.map Sum.inl_injective,hy.map Sum.inr_injective,?_⟩
  intro x hx y hy
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  simp

namespace Enumerates
variable [DecidableEq α] (h : Enumerates S xs)
include h

def positions : Fin xs.length ≃ ↥S :=
  (List.Nodup.getEquiv _ h.nodup).trans (Equiv.subtypeEquivRight h.mem)

theorem size : xs.length = Fintype.card ↥S := by
  simpa using Fintype.card_congr h.positions

def order : Fin (Fintype.card ↥S) ≃ ↥S :=
  (finCongr h.size.symm).trans h.positions

theorem read (f : α → β) : List.ofFn (fun i => f (h.order i)) = xs.map f := by
  rw [List.ofFn_comp' (fun i => (h.order i).val) f]
  apply congrArg (List.map f)
  exact ((List.ofFn_congr h.size xs.get).symm.trans (List.ofFn_get _))

theorem address {i : ℕ} {x : S} (atIndex : xs[i]? = some x.val) :
    (h.order.symm x).val = i := by
  have hi := (List.getElem?_eq_some_iff.mp atIndex).choose
  have pos : i < Fintype.card ↥S := hi.trans_eq h.size
  have eq : h.order ⟨i,pos⟩ = x :=
    Subtype.ext ((List.getElem?_eq_some_iff.mp atIndex).choose_spec)
  rw [← eq,Equiv.symm_apply_apply]

end Enumerates
end RAMLib.Sequence
