module
public import Mathlib.Data.Fintype.EquivFin

/-! Dense numbering by a prefix count in a given physical order.
Every accepted key receives the count just before it is scanned. -/
@[expose] public section
namespace RAMLib.Sequence
open Finset
variable {α : Type*} [Fintype α] {n : ℕ} (e : α ≃ Fin n) (P : α → Prop) [DecidablePred P]

def rankBefore (k : ℕ) := #{x : Subtype P | (e x.val).val < k}

namespace rankBefore
@[simp] theorem zero : rankBefore e P 0 = 0 := by simp [rankBefore]

@[simp] theorem finish : rankBefore e P n = Fintype.card (Subtype P) := by
  simp [rankBefore]

theorem mono : Monotone (rankBefore e P) := fun _ _ h =>
  card_le_card (fun _ hx => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 h⟩)

theorem step (i : Fin n) :
    rankBefore e P (i.val+1) = rankBefore e P i.val + if P (e.symm i) then 1 else 0 := by
  classical
  have same (x : Subtype P) : (e x.val).val = i.val ↔ x.val = e.symm i :=
    Fin.val_inj.trans e.eq_symm_apply.symm
  unfold rankBefore
  split
  next h =>
    have eq : (univ.filter fun x : Subtype P => (e x.val).val < i.val+1) =
        insert ⟨e.symm i,h⟩ (univ.filter fun x : Subtype P => (e x.val).val < i.val) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_insert,Subtype.ext_iff,← same]
      omega
    rw [eq,card_insert_of_notMem (by simp)]
  next h =>
    rw [Nat.add_zero]
    apply congrArg Finset.card
    ext x
    have ne : (e x.val).val ≠ i.val := fun eq => h ((same x).mp eq ▸ x.property)
    simp only [mem_filter,mem_univ,true_and]
    omega

theorem strict (x : Subtype P) {k : ℕ} (lt : (e x.val).val < k) :
    rankBefore e P (e x.val).val < rankBefore e P k := by
  have h := mono e P (show (e x.val).val+1 ≤ k from lt)
  rwa [step,Equiv.symm_apply_apply,ite_eq_left x.property] at h

def index (x : Subtype P) : Fin (Fintype.card (Subtype P)) :=
  ⟨rankBefore e P (e x.val).val, (strict e P x (e x.val).isLt).trans_eq (finish e P)⟩

theorem injective : Function.Injective (index e P) := by
  intro x y h
  have eq := congrArg Fin.val h
  change rankBefore e P (e x.val).val = rankBefore e P (e y.val).val at eq
  rcases lt_trichotomy (e x.val).val (e y.val).val with a|a|a
  · exact ((strict e P x a).ne eq).elim
  · exact Subtype.ext (e.injective (Fin.ext a))
  exact ((strict e P y a).ne eq.symm).elim

noncomputable def numbering : Subtype P ≃ Fin (Fintype.card (Subtype P)) :=
  Equiv.ofBijective (index e P) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective e P, (Fintype.card_fin _).symm⟩)

end rankBefore
end RAMLib.Sequence
