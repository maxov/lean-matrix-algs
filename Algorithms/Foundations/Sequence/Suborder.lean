module

public import Algorithms.Foundations.Sequence.ScanOrder
public import Mathlib.Data.List.FinRange

/-! Number the members of a finite set in the order in which a scan encounters
them. The order of the subtype's own Fintype instance is immaterial. -/
@[expose] public section
namespace RAMLib.Sequence
variable {α β : Type*} [DecidableEq α] {n : ℕ} (e : Fin n ≃ α) (S : Finset α)

namespace Suborder

def kept := (List.ofFn e).filter fun x => decide (x ∈ S)

theorem enumerates : Enumerates S (kept e S) := by
  refine ⟨List.Nodup.filter _ (List.nodup_ofFn.mpr e.injective),?_⟩
  intro x
  simp only [kept,List.mem_filter,List.mem_ofFn,decide_eq_true_eq]
  exact and_iff_right (e.surjective x)

def positions : Fin (kept e S).length ≃ ↥S := (enumerates e S).positions

theorem size : (kept e S).length = Fintype.card ↥S := (enumerates e S).size

end Suborder

open Suborder

def suborder : Fin (Fintype.card ↥S) ≃ ↥S :=
  (enumerates e S).order

theorem suborder_map (f : α → β) :
    List.ofFn (fun i => f (suborder e S i)) =
      ((List.ofFn e).filter fun x => decide (x ∈ S)).map f :=
  (enumerates e S).read f

theorem suborder_scan (f : α → β) :
    List.ofFn (fun i => f (suborder e S i)) =
      ((List.finRange n).filter fun i => decide (e i ∈ S)).map (fun i => f (e i)) := by
  rw [suborder_map, List.ofFn_eq_map, List.filter_map, List.map_map]
  rfl

end RAMLib.Sequence
