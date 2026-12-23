module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.EquivFin

/-! Turn a duplicate-free scan of the range of a finite array into
an explicit permutation of the array's indices. -/
@[expose] public section
namespace RAMLib.Sequence
variable {α : Type*} {n : ℕ} {xs : List α} {f : Fin n → α}

theorem ofFn_permutation (nd : xs.Nodup) (inj : Function.Injective f)
    (cover : ∀ a, a ∈ xs ↔ ∃ i, f i = a) :
    ∃ π : Equiv.Perm (Fin n), xs = List.ofFn (f ∘ π) := by
  classical
  let e : Fin xs.length ≃ Fin n :=
    ((List.Nodup.getEquiv _ nd).trans (Equiv.subtypeEquivRight cover)).trans
      (Equiv.ofInjective f inj).symm
  have len : xs.length = n := by simpa using Fintype.card_congr e
  refine ⟨(finCongr len.symm).trans e,?_⟩
  have eq : f ∘ e = xs.get := by
    funext i
    let z : Set.range f := ⟨xs.get i,(cover _).mp (List.get_mem ..)⟩
    exact congrArg Subtype.val ((Equiv.ofInjective f inj).apply_symm_apply z)
  refine (List.ofFn_get xs).symm.trans ((List.ofFn_congr len xs.get).trans ?_)
  exact congrArg List.ofFn (funext fun i => (congrFun eq _).symm)

end RAMLib.Sequence
