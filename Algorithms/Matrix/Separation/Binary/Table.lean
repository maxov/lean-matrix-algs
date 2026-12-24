import Algorithms.Matrix.Separation.Theory.Oracle
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-!
# Binary rational representation of the augmented Schur sweep

The input table can have arbitrary declared dimensions or ragged rows.
Complete its upper triangle symmetrically using zero for missing entries.
The representation has the exact input semantics on symmetric matrices.
-/
namespace MatrixAlgorithms.PSD
namespace Binary
open Cslib Cslib.LinearAlgebra Matrix MatrixAlgorithms.Rational
variable {n : ℕ}

def symmetric (T : RatTable) : Matrix (Fin T.numRows) (Fin T.numRows) ℚ :=
  Matrix.of fun i j => if i.val < j.val then T.entry i.val j.val else T.entry j.val i.val

theorem symmetric_transpose (T : RatTable) : (symmetric T)ᵀ = symmetric T := by
  ext i j
  rcases lt_trichotomy i j with lt|eq|gt
  · simp [symmetric,lt,lt.asymm]
  · rw [eq]
    rfl
  · simp [symmetric,gt,gt.asymm]

theorem symmetric_ofMatrix (A : Matrix (Fin n) (Fin n) ℚ) (sym : Aᵀ = A) :
    symmetric (RowTable.ofMatrix A) = A := by
  ext i j
  have eq : A j i = A i j := congrArg (fun B : Matrix (Fin n) (Fin n) ℚ => B i j) sym
  simp [symmetric,eq]

def initial (T : RatTable) : RatTable :=
  let n := T.numRows
  RowTable.tabulate (n+n) (n+n) fun i j =>
    if i < n then
      if j < n then (if i < j then T.entry i j else T.entry j i)
      else if n+i = j then 1 else 0
    else if n+j = i then 1 else 0

def update (T : RatTable) (k : ℕ) : RatTable :=
  RowTable.tabulate T.numRows T.numCols fun i j =>
    T.entry i j - T.entry i k * T.entry j k / T.entry k k

def tab (Q : Table n) : RatTable :=
  let e : Index n ≃ Fin (n+n) := finSumFinEquiv
  RowTable.ofMatrix (Matrix.of fun i j => Q (e.symm i) (e.symm j))

theorem tab_entry (Q : Table n) (i j : Index n) :
    (tab Q).entry (finSumFinEquiv i).val (finSumFinEquiv j).val = Q i j := by
  unfold tab
  rw [RowTable.entry_ofMatrix_of_lt _ (finSumFinEquiv i).isLt (finSumFinEquiv j).isLt]
  simp

@[simp] theorem tab_top (Q : Table n) (i j : Fin n) :
    (tab Q).entry i.val j.val = top Q i j :=
  tab_entry Q (.inl i) (.inl j)

@[simp] theorem tab_direction (Q : Table n) (i r : Fin n) :
    (tab Q).entry (n+r.val) i.val = direction Q i r :=
  tab_entry Q (.inr r) (.inl i)

private theorem tabulate_eq (Q : Table n) (g : ℕ → ℕ → ℚ)
    (h : ∀ i j : Index n, g (finSumFinEquiv i).val (finSumFinEquiv j).val = Q i j) :
    RowTable.tabulate (n+n) (n+n) g = tab Q := by
  apply RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_ofMatrix _) rfl rfl
  intro i hi j hj
  change i < n+n at hi
  change j < n+n at hj
  rw [RowTable.entry_tabulate_of_lt g hi hj]
  let e : Index n ≃ Fin (n+n) := finSumFinEquiv
  simpa [e,tab] using (h (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)).trans
    (tab_entry Q (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)).symm

theorem initial_eq (T : RatTable) : initial T = tab (augment (symmetric T)) := by
  apply tabulate_eq
  intro a b
  rcases a with i|i <;> rcases b with j|j <;>
    simp [augment,symmetric,i.isLt,j.isLt,Fin.ext_iff,eq_comm] <;> try split_ifs
  all_goals first | rfl | omega

theorem update_eq (Q : Table n) (p : Fin n) :
    update (tab Q) p.val = tab (residual Q (.inl p)) := by
  apply tabulate_eq
  intro i j
  change (tab Q).entry _ _ - (tab Q).entry _ (finSumFinEquiv (Sum.inl p : Index n)).val *
    (tab Q).entry _ (finSumFinEquiv (Sum.inl p : Index n)).val /
    (tab Q).entry (finSumFinEquiv (Sum.inl p : Index n)).val
      (finSumFinEquiv (Sum.inl p : Index n)).val = _
  rw [tab_entry,tab_entry,tab_entry,tab_entry]
  rfl

end Binary

end MatrixAlgorithms.PSD
