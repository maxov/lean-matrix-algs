import Algorithms.Matrix.Sparse.MulVec.Theory
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! A stack of weighted group sums with one owner per level per item.
Every item contributes exactly once at each level. The transposed
operator gathers one weighted value per level at that item. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset Matrix
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

def flatten {A : Type} [Fintype A] (x : A → ℝ) : Vec (Fintype.card A) :=
  fun j => x ((Fintype.equivFin A).symm j)

@[simp] theorem flatten_at {A : Type} [Fintype A] (x : A → ℝ) (a : A) :
    flatten x (Fintype.equivFin A a) = x a := by simp [flatten]

omit [DecidableEq V] in
theorem sum_flatten (f : V → ℝ) : ∑ i, flatten f i = ∑ v, f v :=
  Fintype.sum_equiv (Fintype.equivFin V).symm _ _ (fun _ => rfl)

omit [DecidableEq V] in
theorem dot_flatten (x y : V → ℝ) :
    dotProduct (flatten x) (flatten y) = ∑ i, x i * y i :=
  sum_flatten (fun i => x i*y i)

variable (owner : I → V → V) (weight : I → V → ℝ)

def groups : COO (Fintype.card (I × V)) (Fintype.card V) (Fintype.card (I × V)) where
  row l := let a := (Fintype.equivFin (I × V)).symm l
           Fintype.equivFin _ (a.1,owner a.1 a.2)
  col l := Fintype.equivFin V ((Fintype.equivFin (I × V)).symm l).2
  value l := let a := (Fintype.equivFin (I × V)).symm l
             weight a.1 (owner a.1 a.2)

def grouped (x : V → ℝ) (a : I × V) :=
  weight a.1 a.2 * ∑ v with owner a.1 v = a.2, x v

def gatherGroups (y : I × V → ℝ) (v : V) :=
  ∑ i, weight i (owner i v) * y (i,owner i v)

theorem groups_mul (x : V → ℝ) :
    (groups owner weight).matrix *ᵥ flatten x = flatten (grouped owner weight x) := by
  classical
  funext j
  obtain ⟨⟨i,u⟩,rfl⟩ := (Fintype.equivFin (I × V)).surjective j
  rw [mul_apply,flatten_at,← (Fintype.equivFin (I × V)).sum_comp,Fintype.sum_prod_type]
  simp only [groups,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,flatten_at]
  rw [sum_eq_single i]
  · simp only [grouped,sum_filter,mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases eq : owner i v = u
    · simp [eq]
    simp [Ne.symm eq,eq]
  · intro k _ ne
    simp [Ne.symm ne]
  simp

omit [DecidableEq V] in
theorem groups_transpose (y : I × V → ℝ) :
    (groups owner weight).matrixᵀ *ᵥ flatten y = flatten (gatherGroups owner weight y) := by
  classical
  funext j
  obtain ⟨v,rfl⟩ := (Fintype.equivFin V).surjective j
  rw [← matrix_swap,mul_apply,flatten_at,← (Fintype.equivFin (I × V)).sum_comp,
    Fintype.sum_prod_type]
  simp [swap,groups,gatherGroups]

end MatrixAlgorithms.COO
