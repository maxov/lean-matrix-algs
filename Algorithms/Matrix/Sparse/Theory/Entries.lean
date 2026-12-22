import Algorithms.Matrix.Sparse.Theory.Groups

/-! Sparse streams indexed by arbitrary finite types. No choice of
an ordering of the stream affects the two products. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset Matrix
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]
  (r : Z → I) (c : Z → J) (a : Z → ℝ)

def entries : COO (Fintype.card I) (Fintype.card J) (Fintype.card Z) where
  row k := Fintype.equivFin I (r ((Fintype.equivFin Z).symm k))
  col k := Fintype.equivFin J (c ((Fintype.equivFin Z).symm k))
  value := flatten a

theorem entries_mul [DecidableEq I] (x : J → ℝ) (i : I) :
    ((entries r c a).matrix *ᵥ flatten x) (Fintype.equivFin I i) =
    ∑ z, if r z = i then a z * x (c z) else 0 := by
  rw [mul_apply,← (Fintype.equivFin Z).sum_comp]
  simp [entries,eq_comm]

theorem entries_transpose [DecidableEq J] (y : I → ℝ) (j : J) :
    ((entries r c a).matrixᵀ *ᵥ flatten y) (Fintype.equivFin J j) =
    ∑ z, if c z = j then a z * y (r z) else 0 := by
  rw [← matrix_swap]
  exact entries_mul c r a y j

variable (S : I → Finset J) (w : I → ℝ)

/-- A sparse weighted set system with one entry per membership. -/
def system := entries (fun z : (i : I) × ↥(S i) => z.1)
  (fun z => z.2.val) (fun z => w z.1)

omit [Fintype J] in
theorem system_size : Fintype.card ((i : I) × ↥(S i)) = ∑ i, (S i).card := by
  simp [Fintype.card_sigma]

theorem system_mul (x : J → ℝ) :
    (system S w).matrix *ᵥ flatten x = flatten (fun i => w i * ∑ j ∈ S i, x j) := by
  classical
  funext l
  obtain ⟨i,rfl⟩ := (Fintype.equivFin I).surjective l
  rw [system,entries_mul,flatten_at,Fintype.sum_sigma]
  simp [← mul_sum]
  exact .inl (sum_attach _ _)

theorem system_transpose [DecidableEq J] (y : I → ℝ) :
    (system S w).matrixᵀ *ᵥ flatten y =
      flatten (fun j => ∑ i, if j ∈ S i then w i * y i else 0) := by
  funext l
  obtain ⟨j,rfl⟩ := (Fintype.equivFin J).surjective l
  rw [system,entries_transpose,flatten_at,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  change (∑ v : ↥(S i), if v.val = j then w i * y i else 0) = _
  rw [sum_coe_sort (S i) (fun k => if k = j then w i * y i else 0)]
  simp

/-- A set system whose physical row numbers are supplied by the caller.
The order of memberships and the column numbering are unchanged. -/
def systemIn (e : I ≃ Fin (Fintype.card I)) :=
  { system S w with
    row := fun k => e ((Fintype.equivFin ((i : I) × ↥(S i))).symm k).1 }

variable (e : I ≃ Fin (Fintype.card I))

theorem systemIn_mul (x : J → ℝ) :
    (systemIn S w e).matrix *ᵥ flatten x = (fun i => w i * ∑ j ∈ S i, x j) ∘ e.symm := by
  classical
  funext k
  obtain ⟨i,rfl⟩ := e.surjective k
  have eq := congrFun (system_mul S w x) (Fintype.equivFin I i)
  rw [mul_apply,flatten_at] at eq
  rw [mul_apply,Function.comp_apply,e.symm_apply_apply,← eq]
  simp only [systemIn,system,entries,Equiv.apply_eq_iff_eq]

theorem systemIn_transpose [DecidableEq J] (y : I → ℝ) :
    (systemIn S w e).matrixᵀ *ᵥ (y ∘ e.symm) =
      flatten (fun j => ∑ i, if j ∈ S i then w i * y i else 0) := by
  rw [← system_transpose S w y,← matrix_swap,← matrix_swap]
  funext k
  rw [mul_apply,mul_apply]
  simp only [swap,systemIn,system,entries,Function.comp_apply,Equiv.symm_apply_apply,flatten_at]

end MatrixAlgorithms.COO
