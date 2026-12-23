import Applications.Cut.Nonuniform.Components.Theory.Basic
import Algorithms.Matrix.RowMajor.Theory

/-! One pass visits all ordered vertex pairs, updating a single component
in place. Within a pass a newly reached vertex may itself propagate. -/
namespace SC.Component
open Finset

variable {n : ℕ} {C D : Fin n → Fin n → ℚ} {S : Finset (Fin n)} {x : Fin n}

theorem mem_expand {V : Type} [Fintype V] [LinearOrder V] {A : V → V → ℚ} {T : Finset V}
    {v : V} : v ∈ expand A T ↔ v ∈ T ∨ ∃ u ∈ T, 0 < A u v ∨ 0 < A v u := by
  simp [expand]

abbrev link (C : Fin n → Fin n → ℚ) (S : Finset (Fin n)) (x y : Fin n) :=
  x ∈ S ∧ (0 < C x y ∨ 0 < C y x)

def visit (C : Fin n → Fin n → ℚ) (S : Finset (Fin n)) (x y : Fin n) :=
  if _ : link C S x y then insert y S else S

def pass (C : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => S
  | j+1 =>
    let T := pass C S j
    if h : j < n*n then
      let i : Fin (n*n) := ⟨j,h⟩
      visit C T i.divNat i.modNat
    else T

def grow (C : Fin n → Fin n → ℚ) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | j+1 => pass C (grow C x j) (n*n)

theorem pass_step (i : Fin (n*n)) :
    pass C S (i.val+1) = visit C (pass C S i.val) i.divNat i.modNat := by
  simp [pass,i.isLt]

theorem pass_mono : Monotone (pass C S) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [pass]
  dsimp only
  split
  · unfold visit
    split
    · exact subset_insert ..
    exact le_rfl
  exact le_rfl

theorem covers : expand C S ⊆ pass C S (n*n) := by
  have subset (k : ℕ) : S ⊆ pass C S k := pass_mono (Nat.zero_le k)
  intro y hy
  rcases mem_expand.mp hy with h|h
  · exact subset _ h
  obtain ⟨x,hx,edge⟩ := h
  let i := finProdFinEquiv (x,y)
  have eq : (i.divNat,i.modNat) = (x,y) := finProdFinEquiv.symm_apply_apply (x,y)
  apply (pass_mono (C := C) (S := S) (show i.val+1 ≤ n*n from i.isLt))
  rw [pass_step i,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2,visit,
    dite_eq_left (show link C (pass C S i.val) x y from ⟨subset _ hx,edge⟩)]
  exact mem_insert_self ..

theorem stays (h : S ⊆ capacityComponent C x) (k : ℕ) :
    pass C S k ⊆ capacityComponent C x := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pass]
    dsimp only
    split
    · unfold visit
      split
      · rename_i step
        refine insert_subset ?_ ih
        rw [capacityComponent_stable C x]
        exact mem_expand.mpr (.inr ⟨_,ih step.1,step.2⟩)
      exact ih
    exact ih

theorem complete (C : Fin n → Fin n → ℚ) (x : Fin n) :
    grow C x n = capacityComponent C x := by
  have lower (j : ℕ) : explore C x j ⊆ grow C x j := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih =>
      rw [grow,explore]
      apply Subset.trans _ covers
      intro y hy
      rcases mem_expand.mp hy with h|h
      · exact mem_union_left _ (ih h)
      obtain ⟨z,hz,edge⟩ := h
      exact mem_expand.mpr (.inr ⟨z,ih hz,edge⟩)
  have upper (j : ℕ) : grow C x j ⊆ capacityComponent C x := by
    induction j with
    | zero =>
      have mem (k : ℕ) : x ∈ explore C x k := by
        induction k with
        | zero => simp [explore]
        | succ k ih => exact mem_union_left _ ih
      exact singleton_subset_iff.mpr (mem _)
    | succ j ih => exact stays ih _
  exact Subset.antisymm (upper n) (by simpa [capacityComponent] using lower n)

end SC.Component
