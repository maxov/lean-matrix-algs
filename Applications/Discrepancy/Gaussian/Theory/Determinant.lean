import Applications.Discrepancy.Signing.Theory.Base

/-! Pivoted determinants over ℂ. The count charges a column scan and
three field operations per new entry, with reuse of the reduced matrix. -/
namespace MatrixDiscrepancy.Gaussian
open Matrix
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

private theorem row_additions (A : Mat n) (i : Fin n) (c : Fin n → ℂ) (hc : c i = 0) :
    (Matrix.of fun j k => A j k + c j * A i k).det = A.det := by
  let T (s : Finset (Fin n)) : Mat n :=
    Matrix.of fun j k => if j ∈ s then A j k + c j * A i k else A j k
  have hi (s : Finset (Fin n)) : T s i = A i := by
    funext j
    simp [T, hc]
  have h (s : Finset (Fin n)) : (T s).det = A.det := by
    induction s using Finset.induction_on with
    | empty =>
      have ht : T ∅ = A := by ext j k; simp [T]
      rw [ht]
    | @insert j s hj ih =>
      by_cases hji : j = i
      · have he : T (insert j s) = T s := by
          refine Matrix.ext fun l k => ?_
          by_cases hl : l = j
          · subst l
            subst j
            rw [hi, hi]
          · simp [T, hl]
        rw [he, ih]
      · have he : T (insert j s) = (T s).updateRow j (T s j + (c j) • T s i) := by
          refine Matrix.ext fun l k => ?_
          rw [hi, Matrix.updateRow_apply]
          by_cases hl : l = j
          · subst l
            simp [T, hj]
          · simp [T, hl]
        rw [he, Matrix.det_updateRow_add_smul_self _ hji, ih]
  have ht : T Finset.univ = Matrix.of fun j k => A j k + c j * A i k := by
    ext j k
    simp [T]
  rw [← ht]
  exact h _

/-- Perform a pivot in column zero and drop the pivot row and column. -/
def reduce (A : Mat (n+1)) (i : Fin (n+1)) : Mat n :=
  Matrix.of fun j k =>
    A (i.succAbove j) k.succ - A (i.succAbove j) 0 / A i 0 * A i k.succ

theorem pivot_det (A : Mat (n+1)) (i : Fin (n+1)) (hi : A i 0 ≠ 0) :
    A.det = (-1) ^ i.val * A i 0 * (reduce A i).det := by
  let c := fun j => if j = i then (0:ℂ) else -(A j 0 / A i 0)
  let T : Mat (n+1) := Matrix.of fun j k => A j k + c j * A i k
  have hd : T.det = A.det := row_additions _ i c (by simp [c])
  have hi0 : T i 0 = A i 0 := by simp [T,c]
  have hj0 (j : Fin (n+1)) (hj : j ≠ i) : T j 0 = 0 := by
    simp [T,c,hj,div_mul_cancel₀ _ hi]
  have hs : T.submatrix i.succAbove Fin.succ = reduce A i := by
    refine Matrix.ext fun j k => ?_
    simp [T,reduce,c,Fin.succAbove_ne,sub_eq_add_neg]
  rw [← hd, Matrix.det_succ_column_zero, Finset.sum_eq_single i, hi0, hs]
  · intro j _ hj
    rw [hj0 j hj, mul_zero, zero_mul]
  · simp

def first (A : Mat (n+1)) : Option (Fin (n+1)) :=
  let s := Finset.univ.filter (fun i => A i 0 ≠ 0)
  if h : s.Nonempty then some (s.min' h) else none

theorem first_spec (A : Mat (n+1)) :
    match first A with
    | none => ∀ i, A i 0 = 0
    | some i => A i 0 ≠ 0 := by
  unfold first
  dsimp only
  by_cases h : (Finset.univ.filter (fun i => A i 0 ≠ 0)).Nonempty
  · rw [dite_eq_left h]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · rw [dite_eq_right h]
    intro i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- An exact scalar evaluation with an arithmetic operation budget. -/
def detRun : {n : ℕ} → Mat n → ℂ × ℕ
  | 0, _ => (1, 0)
  | n+1, A =>
    match first A with
    | none => (0, n+1)
    | some i =>
      let r := detRun (reduce A i)
      ((-1)^i.val * A i 0 * r.1, r.2 + (n+1) + 3*n^2 + 2)

theorem detRun_correct (A : Mat n) :
    (detRun A).1 = A.det ∧ (detRun A).2 ≤ 3*n^3 := by
  induction n with
  | zero => simp [detRun, det_fin_zero]
  | succ n ih =>
    have h := first_spec A
    cases hfirst : first A with
    | none =>
      rw [hfirst] at h
      change ∀ i, A i 0 = 0 at h
      rw [detRun, hfirst]
      constructor
      · simp [Matrix.det_succ_column_zero, h]
      · dsimp only
        nlinarith [Nat.zero_le (n^3)]
    | some i =>
      rw [hfirst] at h
      change A i 0 ≠ 0 at h
      rw [detRun, hfirst]
      obtain ⟨hdet, hc⟩ := ih (reduce A i)
      constructor
      · dsimp only
        rw [hdet, ← pivot_det A i h]
      · dsimp only
        nlinarith

end
end MatrixDiscrepancy.Gaussian
