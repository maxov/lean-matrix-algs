module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn

/-! Number the members of a finite set in the order in which a scan encounters
them. The order of the subtype's own Fintype instance is immaterial. -/
@[expose] public section
namespace RAMLib.Sequence
variable {α β : Type*} [DecidableEq α] {n : ℕ} (e : Fin n ≃ α) (S : Finset α)

namespace Suborder

def kept := (List.ofFn e).filter fun x => decide (x ∈ S)

def positions : Fin (kept e S).length ≃ ↥S :=
  (List.Nodup.getEquiv _ (List.Nodup.filter _ (List.nodup_ofFn.mpr e.injective))).trans
    (Equiv.subtypeEquivRight fun x => by
      simp only [List.mem_filter,List.mem_ofFn,decide_eq_true_eq]
      exact and_iff_right (e.surjective x))

theorem size : (kept e S).length = Fintype.card ↥S := by
  simpa using Fintype.card_congr (positions e S)

end Suborder

open Suborder

def suborder : Fin (Fintype.card ↥S) ≃ ↥S :=
  (finCongr (size e S).symm).trans (positions e S)

theorem suborder_map (f : α → β) :
    List.ofFn (fun i => f (suborder e S i)) =
      ((List.ofFn e).filter fun x => decide (x ∈ S)).map f := by
  rw [List.ofFn_comp' (fun i => (suborder e S i).val) f]
  apply congrArg (List.map f)
  exact ((List.ofFn_congr (size e S) (kept e S).get).symm.trans (List.ofFn_get _))

theorem suborder_scan (f : α → β) :
    List.ofFn (fun i => f (suborder e S i)) =
      ((List.finRange n).filter fun i => decide (e i ∈ S)).map (fun i => f (e i)) := by
  rw [suborder_map, List.ofFn_eq_map, List.filter_map, List.map_map]
  rfl

end RAMLib.Sequence
