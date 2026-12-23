import Applications.Discrepancy.Gaussian.Theory.Inverse.Blocks

/-! Four quadrants share one pair of source indices. -/
namespace MatrixDiscrepancy.Gaussian.Exact
open Matrix
noncomputable section

variable {n : ℕ} {A B : Table n}

def small (i : Fin (n+n)) : Fin n :=
  ⟨i.val % n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

def select (i j : Fin (n+n)) (x : G) : ℚ :=
  if i.val < n then (if j.val < n then x.1 else -x.2)
  else (if j.val < n then x.2 else x.1)

theorem small_left (i : Fin n) : small (i.castAdd n) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem small_right (i : Fin n) : small (i.natAdd n) = i := by
  apply Fin.ext
  simp [small,Nat.mod_eq_of_lt i.isLt]

theorem doubled_entry (A : Table n) (i j : Fin (n+n)) :
    doubled A i j = select i j (A (small i) (small j)) := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp only [doubled,reindex_apply,submatrix_apply,finSumFinEquiv_apply_right,
      finSumFinEquiv_apply_left,finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd,small_left,small_right] <;> simp [blocks,select]

theorem left_re (A : Table n) (i j : Fin n) :
    doubled A (i.castAdd n) (j.castAdd n) = (A i j).1 := by
  rw [doubled_entry,small_left,small_left]; simp [select]

theorem left_im (A : Table n) (i j : Fin n) :
    doubled A (i.natAdd n) (j.castAdd n) = (A i j).2 := by
  rw [doubled_entry,small_right,small_left]; simp [select]

end
end MatrixDiscrepancy.Gaussian.Exact
