import Algorithms.Laplacian.Elimination.Theory.Process

/-! Appendix B. Test the live multi-edge degree against twice the current
mean. The test uses only natural numbers, including on an edgeless graph. -/
namespace GraphAlgorithms.Elim.Low
open Finset
noncomputable section
variable {n : ℕ} {V : Finset (Fin n)} {a z : Store n} {i : Fin n}

def eligible (V : Finset (Fin n)) (a : Store n) :=
  V.filter fun i => degree a.edges i * V.card ≤ 2 * ∑ j ∈ V, degree a.edges j

theorem member (h : i ∈ eligible V a) : i ∈ V := (mem_filter.mp h).1

theorem half (V : Finset (Fin n)) (a : Store n) : V.card ≤ 2 * (eligible V a).card := by
  let D := ∑ j ∈ V, degree a.edges j
  let S := V \ eligible V a
  have card : S.card = V.card - (eligible V a).card :=
    card_sdiff_of_subset (filter_subset _ _)
  by_cases ne : S.Nonempty
  · have b : S.card * (2 * D) < D * V.card := by
      rw [← smul_eq_mul,← sum_const]
      refine lt_of_lt_of_le (sum_lt_sum_of_nonempty ne (g := fun i => degree a.edges i * V.card)
        fun i hi => ?_) ?_
      · obtain ⟨hv,no⟩ := mem_sdiff.mp hi
        exact Nat.lt_of_not_ge (fun le => no (mem_filter.mpr ⟨hv,le⟩))
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset sdiff_subset)
    rw [← mul_assoc,mul_comm D] at b
    have := lt_of_mul_lt_mul_right b (Nat.zero_le _)
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty] at card
  omega

theorem nonempty (h : V.Nonempty) (a : Store n) : (eligible V a).Nonempty := by
  have := half V a
  have := card_pos.mpr h
  exact card_pos.mp (by omega)

inductive Path : Finset (Fin n) → Store n → Store n → Prop
  | stop (s : Store n) : Path ∅ s s
  | step {V : Finset (Fin n)} {s z : Store n} {k : Fin n}
      (hk : k ∈ eligible V s) (t : Tape (degree s.edges k))
      (tail : Path (V.erase k) (s.step k t) z) : Path V s z

theorem Path.forget (h : Path V a z) : Elim.Path V a z := by
  induction h with
  | stop => exact .stop _
  | step hk t _ ih => exact .step (member hk) t ih

theorem Path.draws (h : Path V a z) :
    (z.draws : ℝ) ≤ a.draws + 4 * a.edges.length * harmonic V.card := by
  induction h with
  | stop => simp [harmonic]
  | @step V s z k hk t _ ih =>
    have pos := card_pos.mpr (show V.Nonempty from ⟨_,member hk⟩)
    have bound := (mem_filter.mp hk).2.trans (Nat.mul_le_mul_left 2 (handshake s.edges V))
    have le : (degree s.edges k:ℝ) ≤ 4 * s.edges.length / V.card := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (show degree s.edges k * V.card ≤ 4 * s.edges.length by omega)
    have recH : harmonic V.card = harmonic (V.card-1) + 1 / V.card := by
      conv_lhs => rw [← Nat.sub_add_cancel pos,harmonic]
      rw [← Nat.cast_succ,show (V.card-1).succ = V.card by omega]
    simp only [Store.step,Nat.cast_add,size,card_erase_of_mem (member hk)] at ih
    rw [recH,mul_add,mul_one_div]
    linarith

def expect (f : Store n → ℝ) : ℕ → Finset (Fin n) → Store n → ℝ
  | 0, _, s => f s
  | q+1, U, s =>
    (∑ k ∈ eligible U s, ∑ t, prob (weights s.edges k) t *
      expect f q (U.erase k) (s.step k t)) / (eligible U s).card

def run (V : Finset (Fin n)) (s : Store n) (f : Store n → ℝ) :=
  expect f V.card V s

theorem run_empty (s : Store n) (f : Store n → ℝ) : run ∅ s f = f s := by
  simp [run,expect]

theorem unfold_run (ne : V.Nonempty) (s : Store n) (f : Store n → ℝ) :
    run V s f = (∑ k ∈ eligible V s, ∑ t, prob (weights s.edges k) t *
        run (V.erase k) (s.step k t) f) / (eligible V s).card := by
  unfold run
  conv_lhs => rw [← Nat.sub_add_cancel (card_pos.mpr ne),expect]
  congr 1
  exact sum_congr rfl fun _ hi => by rw [card_erase_of_mem (member hi)]

theorem run_const (V : Finset (Fin n)) (s : Store n) (c : ℝ) :
    run V s (fun _ => c) = c := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|h
    · exact run_empty _ _
    rw [unfold_run h]
    have eq (k) (hk : k ∈ eligible V s) :
        (∑ t, prob (weights s.edges k) t *
          run (V.erase k) (s.step k t) (fun _ => c)) = c := by
      simp_rw [ih _ (erase_ssubset (member hk))]
      rw [← sum_mul,prob_sum _ (weights_pos _ _),one_mul]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_div_cancel_left₀]
    exact_mod_cast (card_pos.mpr (nonempty h s)).ne'

theorem run_mono {f g : Store n → ℝ} (h : ∀ y, Path V a y → f y ≤ g y) :
    run V a f ≤ run V a g := by
  induction V using Finset.strongInductionOn generalizing a with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [run_empty,run_empty]
      exact h a (.stop _)
    rw [unfold_run ne,unfold_run ne]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun k hk => sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ (weights_pos _ _) _)
    exact ih _ (erase_ssubset (member hk)) (fun y path => h y (.step hk t path))

theorem run_scale (V : Finset (Fin n)) (s : Store n) (c : ℝ) (f : Store n → ℝ) :
    run V s (fun z => c * f z) = c * run V s f := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [run_empty,run_empty]
    rw [unfold_run ne,unfold_run ne,← mul_div_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [ih _ (erase_ssubset (member hi)),mul_left_comm]

end
end GraphAlgorithms.Elim.Low
