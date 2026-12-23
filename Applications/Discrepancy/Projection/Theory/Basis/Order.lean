import Applications.Discrepancy.Projection.Theory.RowSelect

/-! An increasing scan appends a single row to the packed matrix.
The statement also covers insertion into an empty basis. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect

variable {n d : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n} {S : Finset (Fin n)}

def Earlier (S : Finset (Fin n)) (u : Fin n) := ∀ v ∈ S, v < u

theorem Earlier.fresh (h : Earlier S u) : u ∉ S := fun hu => lt_irrefl _ (h u hu)

theorem Earlier.card (h : Earlier S u) : (insert u S).card = S.card+1 :=
  Finset.card_insert_of_notMem h.fresh

theorem Earlier.order (h : Earlier S u) (i : Fin (insert u S).card) :
    (insert u S).orderEmbOfFin rfl i =
      if hi : i.val < S.card then S.orderEmbOfFin rfl ⟨i.val,hi⟩ else u := by
  let f (j : Fin (insert u S).card) :=
    if hj : j.val < S.card then S.orderEmbOfFin rfl ⟨j.val,hj⟩ else u
  have mem (j) : f j ∈ insert u S := by unfold f; split <;> simp
  have mono : StrictMono f := by
    intro j k hlt
    have := h.card
    have hj : j.val < S.card := by omega
    rw [show f j = _ from dite_eq_left hj]
    unfold f
    split
    · exact (S.orderEmbOfFin rfl).strictMono (show j.val < k.val from hlt)
    · exact h _ (Finset.orderEmbOfFin_mem _ _ _)
  exact congrFun (Finset.orderEmbOfFin_unique rfl mem mono).symm i

theorem Earlier.packed (h : Earlier S u) (J : Matrix (Fin n) (Fin d) ℚ)
    (i : Fin (insert u S).card) (j : Fin d) :
    packedRows J (insert u S) i j =
      if hi : i.val < S.card then packedRows J S ⟨i.val,hi⟩ j else J u j := by
  change J ((insert u S).orderEmbOfFin rfl i) j = _
  rw [h.order]
  split <;> rfl

end MatrixDiscrepancy.RationalProjector.RowSelect
