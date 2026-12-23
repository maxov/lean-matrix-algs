import Applications.Discrepancy.Projection.Theory.Run

/-!
# First admissible rational projected column

Compute the projected columns once and examine them in increasing index
order. For the first nonzero column satisfying the kernel and quadratic
tests, return its index and the column divided by its largest absolute
coordinate. The second component counts every column tested.
-/

namespace MatrixDiscrepancy.RationalProjector.RowSelect
open Matrix
variable {n d : ℕ}
variable (J : Matrix (Fin n) (Fin d) ℚ) (w : Fin d → ℚ)
variable (E : Matrix (Fin d) (Fin d) ℚ)

def passes (v : Fin d → ℚ) : Bool :=
  decide (v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight w v ∧ v ⬝ᵥ (E *ᵥ v) ≤ weight w v / 32)

theorem passes_iff (v : Fin d → ℚ) :
    passes J w E v = true ↔
      v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight w v ∧ v ⬝ᵥ (E *ᵥ v) ≤ weight w v / 32 := by
  rw [passes, decide_eq_true_eq]

def scanAux (P : Matrix (Fin d) (Fin d) ℚ) :
    List (Fin d) → Option (Fin d × (Fin d → ℚ)) × ℕ
  | [] => (none, 0)
  | i :: l =>
    let v := P.col i
    if passes J w E v then (some (i, normalize v), 1)
    else
      let r := scanAux P l
      (r.1, r.2 + 1)

def scanColumns : Option (Fin d × (Fin d → ℚ)) × ℕ :=
  let P := projectionData J w
  scanAux J w E (MatrixAlgorithms.Elimination.readMatrix P) (List.finRange d)

theorem scanAux_count (P : Matrix (Fin d) (Fin d) ℚ) (l : List (Fin d)) :
    (scanAux J w E P l).2 ≤ l.length := by
  induction l with
  | nil => simp [scanAux]
  | cons i l ih =>
    rw [scanAux]
    dsimp only
    split
    · simp
    · exact Nat.succ_le_succ ih

/-- Even for inputs outside the hypotheses of the column estimate,
the scan terminates within d tests. -/
theorem scanColumns_count : (scanColumns J w E).2 ≤ d := by
  simpa only [List.length_finRange] using!
    scanAux_count J w E (projection J w) (List.finRange d)

private theorem scanAux_success (P : Matrix (Fin d) (Fin d) ℚ) (l : List (Fin d))
    (h : ∃ i ∈ l, passes J w E (P.col i) = true) :
    ∃ i pre post, l = pre ++ i :: post ∧
      scanAux J w E P l = (some (i, normalize (P.col i)), pre.length + 1) ∧
      passes J w E (P.col i) = true ∧
      ∀ j ∈ pre, passes J w E (P.col j) = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : passes J w E (P.col a) = true
    · exact ⟨a,[],l,rfl,by simp [scanAux,ha],ha,by simp⟩
    obtain ⟨i,hi,hp⟩ := h
    have hm : i ∈ l := (List.mem_cons.mp hi).resolve_left (by
      intro he
      exact ha (he ▸ hp))
    obtain ⟨k,u,v,he,hr,hk,hf⟩ := ih ⟨i,hm,hp⟩
    refine ⟨k,a :: u,v,by rw [he, List.cons_append], ?_,hk,?_⟩
    · simp only [scanAux, ite_eq_right ha, hr, List.length_cons]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Bool.eq_false_iff.mpr ha
      · exact hf j hj

private theorem fin_prefix {i : Fin d} {pre post : List (Fin d)}
    (h : List.finRange d = pre ++ i :: post) :
    i.val = pre.length ∧ ∀ j : Fin d, j < i → j ∈ pre := by
  have hlen : pre.length < (List.finRange d).length := by
    rw [h, List.length_append, List.length_cons]
    omega
  have ht : (List.finRange d)[pre.length] = i := by
    simp only [h, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have hval : i.val = pre.length := by
    rw [← ht, List.getElem_finRange]
    rfl
  refine ⟨hval, fun j hj => ?_⟩
  have hj' : j.val < pre.length := hval ▸ (show j.val < i.val from hj)
  have he : (List.finRange d)[j.val] = j := by
    rw [List.getElem_finRange]
    rfl
  simp only [h, List.getElem_append_left hj'] at he
  exact List.mem_iff_getElem.mpr ⟨j.val,hj',he⟩

/-- The returned index witnesses the first valid projected column.
Its normalized direction is still feasible and attains unit infinity norm. -/
theorem scanColumns_spec (hw : ∀ i, 0 < w i)
    (N : ℕ) (hn : 0 < N) (hr : n ≤ N) (hc : d = 2*N)
    (hE : (E.map (Rat.castHom ℝ)).PosSemidef) (hdiag : ∀ i, E i i ≤ w i / 64) :
    ∃ i : Fin d,
      let P := proj (restrictRows J (select J).1) w
      let v := P.col i
      let u := normalize v
      scanColumns J w E = (some (i,u), i.val + 1) ∧ i.val + 1 ≤ d ∧
      (∀ j < i, passes J w E (P.col j) = false) ∧
      v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight w v ∧ v ⬝ᵥ (E *ᵥ v) ≤ weight w v / 32 ∧
      (∀ j, |u j| ≤ 1) ∧ (∃ j, |u j| = 1) ∧
      J *ᵥ u = 0 ∧ 0 < weight w u ∧ u ⬝ᵥ (E *ᵥ u) ≤ weight w u / 32 := by
  let P := proj (restrictRows J (select J).1) w
  obtain ⟨i,hi⟩ := rational_column J w hw N hn hr hc E hE hdiag
  have he : ∃ k ∈ List.finRange d, passes J w E (P.col k) = true :=
    ⟨i, List.mem_finRange i, (passes_iff J w E _).mpr hi⟩
  obtain ⟨k,pre,post,hl,hq,hp,hf⟩ := scanAux_success J w E P _ he
  obtain ⟨hval,hm⟩ := fin_prefix hl
  obtain ⟨hv,hker,hpos,hcost⟩ := (passes_iff J w E _).mp hp
  obtain ⟨hb,hu⟩ := normalize_bounds _ hv
  refine ⟨k, ?_, k.isLt, fun j hj => hf j (hm j hj), hv, hker, hpos, hcost,
    hb, hu, normalize_cost J w E _ hv hker hpos hcost⟩
  change scanAux J w E (projection J w) (List.finRange d) = _
  rw [projection_eq, hval]
  exact hq

end MatrixDiscrepancy.RationalProjector.RowSelect
