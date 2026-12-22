module
public import Algorithms.Foundations.Sequence.ScanOrder
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Embed a local numbering as an initial interval in a global one.
Unused labels occupy the complement, in arbitrary order. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α} {n : ℕ}
    (e : Fin n ≃ ↥S)

def prefixOrder : α ≃ Fin (Fintype.card α) :=
  (Equiv.sumCompl (· ∈ S)).symm.trans <|
    (Equiv.sumCongr e.symm (Fintype.equivFin {x // x ∉ S})).trans <|
      finSumFinEquiv.trans (finCongr (by
        have eq : Fintype.card {x // x ∈ S} = n :=
          (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
        rw [Fintype.card_subtype_compl,← eq,Nat.add_sub_of_le (Fintype.card_subtype_le _)]))

theorem prefixOrder_at {x : α} (hx : x ∈ S) :
    (prefixOrder e x).val = (e.symm ⟨x,hx⟩).val := by
  simp [prefixOrder,Equiv.sumCompl_symm_apply_of_pos hx]

theorem prefixOrder_mem (x : α) : (prefixOrder e x).val < n ↔ x ∈ S := by
  by_cases hx : x ∈ S
  · rw [prefixOrder_at e hx]
    exact iff_of_true (Fin.isLt _) hx
  simp [prefixOrder,Equiv.sumCompl_symm_apply_of_neg hx,hx]

theorem Enumerates.prefix_address {xs : List α} (h : Enumerates S xs)
    {x : α} {i : ℕ} (atIndex : xs[i]? = some x) :
    (prefixOrder h.order x).val = i := by
  have mem := (h.mem x).mp (List.mem_of_getElem? atIndex)
  rw [prefixOrder_at _ mem]
  exact h.address atIndex

end RAMLib.Sequence
