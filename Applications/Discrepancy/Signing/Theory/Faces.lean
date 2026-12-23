import Applications.Discrepancy.Signing.Theory.State

/-!
# Rounding by passage to a smaller face

A coordinate can be deleted while retaining the same positive definite
margin. The potential need not be compared across different faces. Every
surviving slack is literally unchanged.
-/

namespace MatrixDiscrepancy
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι δ : Type} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
variable {p : ℕ} {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K : Matrix δ δ ℂ} {x r : ι → ℝ} {M : Matrix δ δ ℂ}

private lemma sum_delete {E : Type} [AddCommMonoid E] (i : ι) (f : ι → E) :
    (∑ j, f j) = f i + ∑ j : {j // j ≠ i}, f j.val := by
  simpa using (Fintype.sum_subtype_add_sum_subtype (fun j => j = i) f).symm

/-- Charge the signed summand to the margin budget and forget the coordinate.
The inequality is valid even before the coordinate reaches an endpoint. -/
theorem Feas.delete (h : Feas A K x r M) (i : ι) :
    Feas (B := fun j : {j // j ≠ i} => B j.val) (fun j => A j.val)
      (K - x i • B i) (fun j => x j.val) (fun j => r j.val) M := by
  refine ⟨fun j => h.cube j.val, fun j => h.pos j.val, h.pd, ?_, fun j => h.slack j.val⟩
  rw [le_sub_iff_add_le', add_left_comm]
  have ht := h.margin
  rw [sum_delete i] at ht
  exact (add_le_add le_rfl (add_le_add ((A i).lower _ _ (h.cube i) (h.pos i)) le_rfl)).trans ht

omit [DecidableEq ι] in
private theorem empty_rounding [IsEmpty ι] (h : Feas A K x r M) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∑ i, s i • B i) ≤ K := by
  refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  have hm := h.margin
  simp only [Fintype.sum_empty, add_zero] at hm ⊢
  exact h.pd.posSemidef.nonneg.trans hm

private theorem round_le (ep : Endpoint) (hp : 2 ≤ p) (n : ℕ)
    (hn : Fintype.card ι ≤ n) (h : Feas A K x r M) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∑ i, s i • B i) ≤ K := by
  induction n generalizing ι K M with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    exact empty_rounding h
  | succ n ih =>
    rcases isEmpty_or_nonempty ι with hempty | hne
    · exact empty_rounding h
    obtain ⟨y, u, N, hy, i, hi⟩ := ep ι δ p hp B A K x r M h
    have hcard : Fintype.card {j : ι // j ≠ i} ≤ n := by
      have hlt := Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (not_not.mpr rfl)
      exact Nat.le_of_lt_succ (hlt.trans_le hn)
    obtain ⟨w, hw, hbudget⟩ := ih hcard (hy.delete i)
    let s := fun j : ι => if hj : j ≠ i then w ⟨j, hj⟩ else y i
    refine ⟨s, ?_, ?_⟩
    · intro j
      by_cases hj : j ≠ i
      · simpa only [s, dite_eq_left hj] using hw ⟨j, hj⟩
      · simpa only [s, dite_eq_right hj] using hi
    · rw [sum_delete i]
      have hs : s i = y i := dite_eq_right (not_not.mpr rfl)
      have ht (j : {j // j ≠ i}) : s j.val = w j := dite_eq_left j.property
      simpa only [hs, ht] using le_sub_iff_add_le'.mp hbudget

/-- Any feasible instance admits a complete signing once the endpoint theorem
is available. The induction passes to a subtype, avoiding a relabeling of signs. -/
theorem rounding (ep : Endpoint) (hp : 2 ≤ p) (h : Feas A K x r M) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∑ i, s i • B i) ≤ K :=
  round_le ep hp (Fintype.card ι) le_rfl h

end MatrixDiscrepancy
