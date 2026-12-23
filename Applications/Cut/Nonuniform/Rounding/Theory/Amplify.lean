import Applications.Cut.Nonuniform.Rounding.Theory.Basic

/-!
Independent repetition uses the uniform distribution on tuples of seeds.
Within each trial, every scale still uses the same projection.
-/

noncomputable section
open Finset
namespace SC

variable {Ω : Type} [Fintype Ω]

private theorem prob_complement [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  classical
  unfold prob
  conv_rhs =>
    lhs
    rw [← av_const (α := Ω) 1]
  rw [← av_sub]
  congr 1
  funext w
  by_cases h : E w <;> simp [h]

private theorem av_tuple (f : Ω → ℝ) (m : ℕ) :
    av (fun w : Fin m → Ω => ∏ i, f (w i)) = (av f)^m := by
  unfold av RAMLib.Random.mean
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Ω) (fun _ w => f w)]
  simp only [prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, div_pow]

/-- The probability that none of the independent trials succeeds. -/
theorem prob_none [Nonempty Ω] (E : Ω → Prop) (m : ℕ) :
    prob (fun w : Fin m → Ω => ∀ i, ¬ E (w i)) = (1 - prob E)^m := by
  classical
  rw [← prob_complement E]
  unfold prob
  rw [← av_tuple]
  congr 1
  funext w
  by_cases h : ∀ i, ¬ E (w i)
  · rw [ite_eq_left h]
    exact (prod_eq_one fun i _ => ite_eq_left (h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

/-- Exact success probability after independent repetitions, including zero trials. -/
theorem prob_repeat [Nonempty Ω] (E : Ω → Prop) (m : ℕ) :
    prob (fun w : Fin m → Ω => ∃ i, E (w i)) = 1 - (1 - prob E)^m := by
  rw [← prob_none, ← prob_complement]
  simp only [not_forall, not_not]

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {d C D : V → V → ℝ} {v : V → I → ℝ} {P : Plan V}

/-- Failure means that none of the sampled scores admits a winning sweep cut. -/
theorem plan_failure (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (pg : Good d v P) (hn : 2 ≤ Fintype.card V) (hc : ∀ x y, 0 ≤ C x y)
    (hw : ∀ x y, 0 ≤ D x y) (hp : 0 < cost D d) (m : ℕ) :
    prob (fun w : Fin m → Coins I P.radii => ∀ i, ¬ sweepWins C D d (sampler d v P (w i))) ≤
      (1 - 1/67108864)^m := by
  rw [prob_none (fun w => sweepWins C D d (sampler d v P w))]
  apply pow_le_pow_left₀ _ (sub_le_sub_left (plan_success hd hv pg hn hc hw hp) 1)
  rw [← prob_complement]
  exact av_nonneg fun _ => by split <;> norm_num

/-- The plan is fixed across trials, while their seeds are independent. -/
theorem plan_amplified (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (pg : Good d v P) (hn : 2 ≤ Fintype.card V) (hc : ∀ x y, 0 ≤ C x y)
    (hw : ∀ x y, 0 ≤ D x y) (hp : 0 < cost D d) (m : ℕ) :
    1 - (1 - 1/67108864)^m ≤
      prob (fun w : Fin m → Coins I P.radii => ∃ i, sweepWins C D d (sampler d v P (w i))) := by
  have h := sub_le_sub_left (plan_failure hd hv pg hn hc hw hp m) 1
  rw [← prob_complement] at h
  simpa only [not_forall, not_not] using h

end SC
