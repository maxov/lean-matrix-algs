module
public import Algorithms.Foundations.Sequence.Buckets
public import Mathlib.Data.List.Nodup

/-! Scanning a subset of the keys visits each active payload with a
selected key exactly once, in the order supplied by the buckets. -/
@[expose] public section
namespace RAMLib.Sequence.Buckets.Stores
variable {α β : Type} {a : Buckets α β} {key : β → α} {active : β → Prop}
  (h : a.Stores active key) {xs : List α}
include h

theorem scan_nodup (nd : xs.Nodup) : (xs.flatMap a).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => h.unique v, nd.pairwise_of_forall_ne ?_⟩
  intro v _ w _ ne i hv hw
  exact ne (((h.mem v i).mp hv).2.symm.trans ((h.mem w i).mp hw).2)

theorem mem_scan (i : β) : i ∈ xs.flatMap a ↔ active i ∧ key i ∈ xs := by
  simp only [List.mem_flatMap,h.mem]
  exact ⟨fun ⟨_,hv,ha,eq⟩ => ⟨ha,eq.symm ▸ hv⟩,fun ⟨ha,hv⟩ => ⟨_,hv,ha,rfl⟩⟩

end RAMLib.Sequence.Buckets.Stores
