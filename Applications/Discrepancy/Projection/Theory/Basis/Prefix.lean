import Applications.Discrepancy.Projection.Theory.Basis.Order

/-! Relate the increasing machine scan to the reverse recursion in
`select`. The final membership vector recovers every subset in the log. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect

variable {n d : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n} {S : Finset (Fin n)}

def basis (J : Matrix (Fin n) (Fin d) ℚ) (i : ℕ) :=
  (run J ((List.finRange n).take i).reverse).1

theorem basis_zero (J : Matrix (Fin n) (Fin d) ℚ) : basis J 0 = ∅ := rfl

theorem basis_end (J : Matrix (Fin n) (Fin d) ℚ) : basis J n = (select J).1 := by
  rw [basis,List.take_of_length_le (by simp),select]

theorem basis_next (J : Matrix (Fin n) (Fin d) ℚ) (i : Fin n) :
    basis J (i.val+1) = if test J (insert i (basis J i.val)) then
      insert i (basis J i.val) else basis J i.val := by
  unfold basis
  rw [List.take_succ_eq_append_getElem (by simp),List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.getElem_finRange,run]
  rfl

theorem basis_before (J : Matrix (Fin n) (Fin d) ℚ) (i : ℕ) (le : i ≤ n) :
    ∀ v ∈ basis J i, v.val < i := by
  induction i with
  | zero => simp [basis_zero]
  | succ i ih =>
    rw [basis_next J ⟨i,le⟩]
    intro v hv
    split at hv
    · rcases Finset.mem_insert.mp hv with rfl | mem
      · exact Nat.lt_succ_self _
      · exact (ih (by omega) _ mem).trans (Nat.lt_succ_self _)
    · exact (ih (by omega) _ hv).trans (Nat.lt_succ_self _)

theorem before (J : Matrix (Fin n) (Fin d) ℚ) (u : Fin n) : Earlier (basis J u.val) u :=
  basis_before J u.val u.isLt.le

def mask (S : Finset (Fin n)) (u : Fin n) : ℚ := if u ∈ S then 1 else 0

theorem mask_next (J : Matrix (Fin n) (Fin d) ℚ) (u : Fin n) :
    mask (basis J (u.val+1)) u = if test J (insert u (basis J u.val)) then 1 else 0 := by
  rw [basis_next]
  split <;> simp [mask,(before J u).fresh]

theorem mask_keep (J : Matrix (Fin n) (Fin d) ℚ) {v : Fin n} (h : v < u) :
    mask (basis J (u.val+1)) v = mask (basis J u.val) v := by
  rw [basis_next]
  split <;> simp [mask,h.ne]

theorem history (J : Matrix (Fin n) (Fin d) ℚ) (i : ℕ) (le : i ≤ n) :
    (run J ((List.finRange n).take i).reverse).2 =
      (((List.finRange n).take i).reverse.map (fun u => insert u (basis J u.val))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.take_succ_eq_append_getElem (by simpa),List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.getElem_finRange,run,List.map_cons]
    exact congrArg (List.cons _) (ih (by omega))

theorem basis_filter (J : Matrix (Fin n) (Fin d) ℚ) (i : ℕ) (le : i ≤ n) :
    basis J i = ((select J).1).filter (fun u => u.val < i) := by
  have step (j : ℕ) (lo : i ≤ j) (hi : j ≤ n) :
      (basis J j).filter (fun u => u.val < i) = basis J i := by
    induction j,lo using Nat.le_induction with
    | base => exact Finset.filter_true_of_mem (basis_before J i le)
    | succ j lo ih =>
      rw [basis_next J ⟨j,hi⟩]
      split
      · rw [Finset.filter_insert,ite_eq_right (show ¬ j < i by omega)]
        exact ih (by omega)
      · exact ih (by omega)
  rw [← basis_end]
  exact (step n le le_rfl).symm

theorem log_eq (J : Matrix (Fin n) (Fin d) ℚ) : (select J).2 =
    ((List.finRange n).reverse.map fun i => insert i ((select J).1.filter (· < i))) := by
  have h := history J n le_rfl
  rw [List.take_of_length_le (by simp)] at h
  exact h.trans (List.map_congr_left fun i _ => congrArg (insert i) (basis_filter J i.val i.isLt.le))

end MatrixDiscrepancy.RationalProjector.RowSelect
