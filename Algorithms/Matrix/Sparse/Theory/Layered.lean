import Algorithms.Matrix.Sparse.Theory.Scatter
import Mathlib.Data.Fintype.BigOperators

/-! Sparse set systems with disjoint rows within each level. A pair of
endpoints contributes to at most two rows per level. Empty rows and
missing memberships are allowed. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset
variable {V I J L : Type*} {C : I → Finset V}

structure Layered (C : I → Finset V) (L : Type*) where
  level : I → L
  owner : L → V → Option I
  lookup : ∀ l v i, owner l v = some i ↔ level i = l ∧ v ∈ C i

namespace Layered

def ofDisjoint (level : I → L)
    (unique : ∀ i j, level i = level j → ∀ v, v ∈ C i → v ∈ C j → i = j) : Layered C L := by
  classical
  let key (l : L) (v : V) : Option I :=
    if h : ∃ i, level i = l ∧ v ∈ C i then some h.choose else none
  refine ⟨level,key,?_⟩
  intro l v i
  unfold key
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun hi =>
      unique _ _ (h.choose_spec.1.trans hi.1.symm) v h.choose_spec.2 hi.2⟩
  next h => simp [show ¬ (level i = l ∧ v ∈ C i) from fun k => h ⟨i,k⟩]

theorem unique (a : Layered C L) {i j : I} (h : a.level i = a.level j)
    {v : V} (x : v ∈ C i) (y : v ∈ C j) : i = j :=
  Option.some.inj (((a.lookup _ _ _).mpr ⟨h,x⟩).symm.trans ((a.lookup _ _ _).mpr ⟨rfl,y⟩))

def reindex (a : Layered C L) (f : J → I) (inj : Function.Injective f) :
    Layered (C ∘ f) L :=
  ofDisjoint (a.level ∘ f) fun _ _ h _ x y => inj (a.unique h x y)

variable [DecidableEq I]

def charge {R : Type*} [Zero R] (x y : Option I) (w : R) (i : I) : R :=
  if x = y then 0 else if x = some i ∨ y = some i then w else 0

theorem charge_eq {R : Type*} [Zero R] (x y : Option I) (w : R) (i : I) :
    charge x y w i = if ¬ (x = some i ↔ y = some i) then w else 0 := by
  unfold charge
  split_ifs <;> grind

theorem charge_sum [Fintype L] [DecidableEq V] {R : Type*} [AddCommMonoid R]
    (a : Layered C L) (u v : V) (w : R) (i : I) :
    ∑ l, charge (a.owner l u) (a.owner l v) w i = if ¬ (u ∈ C i ↔ v ∈ C i) then w else 0 := by
  classical
  rw [sum_eq_single (a.level i)]
  · simp only [charge_eq,a.lookup,true_and]
  · intro l _ ne
    simp [charge_eq,a.lookup,Ne.symm ne]
  simp

end Layered
end MatrixAlgorithms.COO
