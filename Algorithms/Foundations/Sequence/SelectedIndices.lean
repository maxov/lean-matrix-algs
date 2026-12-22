module
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.OfFn

/-! Run a stable filter on the indices of a stream. A record writer
can use the original position even when earlier records were dropped. -/
@[expose] public section
namespace RAMLib.Sequence
variable {α β : Type*} (xs : List α) (keep : α → Bool)

def selectedIndices := (List.finRange xs.length).filter (keep ∘ xs.get)

theorem selected_get : (selectedIndices xs keep).map xs.get = xs.filter keep := by
  rw [selectedIndices,← List.filter_map,← List.ofFn_eq_map,List.ofFn_get]

theorem selected_length : (selectedIndices xs keep).length = (xs.filter keep).length := by
  rw [← List.length_map (f := xs.get),selected_get]

theorem selected_records (record : α → List β) (emit : Fin xs.length → List β)
    (agree : ∀ i, keep (xs.get i) → record (xs.get i) = emit i) :
    (xs.filter keep).flatMap record = (selectedIndices xs keep).flatMap emit := by
  rw [← selected_get,List.flatMap_map]
  exact List.flatMap_congr fun i hi => agree i (List.mem_filter.mp hi).2

end RAMLib.Sequence
