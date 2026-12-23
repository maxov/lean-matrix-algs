import Algorithms.Laplacian.Schur.Theory.Basic

/-! Compile a single Schur step into elementary row additions. Both the
forward and transposed action are taken from the sparse RAM implementation. -/
namespace GraphAlgorithms.Schur
noncomputable section
open MatrixAlgorithms (Vec)
open Matrix Finset MatrixAlgorithms.SparseFactor
variable {n : ℕ} {A : Mat n}

def coeff {K : Type} [Field K] (A : Mat n K) (k i : Fin n) :=
  if i = k then 0 else -(A i k / A k k)

/-- Skip the diagonal and structurally zero entries. -/
def record {K : Type} [Field K] [DecidableEq K] (A : Mat n K) (k i : Fin n) :
    Option (Edit n K) :=
  if hi : i = k then none else
  if A i k = 0 then none else some ⟨i,k,coeff A k i,hi⟩

def edits {K : Type} [Field K] [DecidableEq K] (A : Mat n K) (k : Fin n) :=
  (List.finRange n).filterMap (record A k)

theorem row_updates (A : Mat n) (k : Fin n) (l : List (Fin n)) (nd : l.Nodup)
    (x : Vec n) (j : Fin n) :
    MatrixAlgorithms.SparseFactor.run (l.filterMap (record A k)) x j =
      x j + if j ∈ l then coeff A k j * x k else 0 := by
  induction l generalizing x with
  | nil => simp [MatrixAlgorithms.SparseFactor.run]
  | cons i l ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    by_cases e : i = k
    · subst i
      rw [show record A k k = none by simp [record]]
      change MatrixAlgorithms.SparseFactor.run (l.filterMap (record A k)) x j = _
      rw [ih tail]
      by_cases a : j = k <;> simp [a,coeff]
    by_cases z : A i k = 0
    · rw [show record A k i = none by simp [record,e,z]]
      change MatrixAlgorithms.SparseFactor.run (l.filterMap (record A k)) x j = _
      rw [ih tail]
      by_cases a : j = i <;> simp [a,coeff,z]
    let u : Edit n := ⟨i,k,coeff A k i,e⟩
    rw [show record A k i = some u by simp [record,e,z,u]]
    change MatrixAlgorithms.SparseFactor.run (l.filterMap (record A k)) (u.apply x) j = _
    rw [ih tail]
    by_cases a : j = i
    · simp [a,out,u,Edit.apply]
    · simp [a,u,Edit.apply,Ne.symm e]

theorem run_edits (A : Mat n) (k : Fin n) (x : Vec n) (i : Fin n) :
    MatrixAlgorithms.SparseFactor.run (edits A k) x i = x i + coeff A k i * x k := by
  rw [edits, row_updates _ _ _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange i)]

theorem clear (h : Network A) (k i : Fin n) (ne : i ≠ k) :
    A i k + coeff A k i * A k k = 0 := by
  rw [coeff,ite_eq_right ne]
  by_cases z : A k k = 0
  · rw [h.symm i k,h.zero_row z]; ring
  rw [neg_mul, div_mul_cancel₀ _ z, add_neg_cancel]

/-- Row i after the matching row and column operations. -/
theorem pivot_row (h : Network A) (k i : Fin n) :
    MatrixAlgorithms.SparseFactor.run (edits A k) (A i + coeff A k i • A k) = separate A k i := by
  funext j
  rw [run_edits]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,separate,of_apply]
  by_cases e : i = k
  · subst i
    have z : coeff A k k = 0 := by simp [coeff]
    rw [ite_eq_left rfl, z, zero_mul, zero_mul, add_zero, add_zero]
    by_cases a : j = k
    · simp [a,z]
    rw [ite_eq_right a,h.symm k j]
    exact clear h k j a
  rw [clear h k i e, mul_zero,add_zero,ite_eq_right e,coeff,ite_eq_right e,schur,of_apply]
  ring

theorem pivot_spec (h : Network A) (k : Fin n) (x : Vec n) :
    MatrixAlgorithms.SparseFactor.run (edits A k) (A *ᵥ MatrixAlgorithms.SparseFactor.run (transposed (edits A k)) x) = separate A k *ᵥ x := by
  funext i
  rw [run_edits]
  change dotProduct (A i) _ + coeff A k i * dotProduct (A k) _ =
    dotProduct (separate A k i) x
  rw [← pivot_row h, adjoint, add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem pivot_energy (h : Network A) (k : Fin n) (x : Vec n) :
    quad A (MatrixAlgorithms.SparseFactor.run (transposed (edits A k)) x) =
      A k k * (x k)^2 + quad (schur A k) x := by
  rw [quad, dotProduct_comm, ← adjoint, pivot_spec h, dotProduct_comm]
  have eq : separate A k *ᵥ x = Pi.single k (A k k * x k) + schur A k *ᵥ x := by
    funext i
    by_cases e : i = k
    · subst i
      simp [separate, mulVec, dotProduct, schur_zero h, ite_mul]
    simp [separate,e,mulVec]
  rw [eq, dotProduct_add, dotProduct_single, quad]
  ring

end
end GraphAlgorithms.Schur
