import Algorithms.Laplacian.Concentration.Theory.ExponentialBarrier

/-! Stop the analysis at the first unsafe prefix. The executable program
and the finite sampling law continue without any spectral test. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor Moment
variable {n m d r : ℕ} {G : Graph n m} {U : Fin d → Vec n}
  {V : Finset (Fin n)} {a : Store n} {l : List (Fin n)} {E : Mat n} {s : ℝ}

def growth (q : ℕ) := Real.exp (3 * harmonic q)

theorem growth_step {q : ℕ} (pos : 0 < q) :
    growth (q-1) * (1 + 3 / q) ≤ growth q := by
  have recH : harmonic q = harmonic (q - 1) + 1 / q := by
    conv_lhs => rw [← Nat.sub_add_cancel pos,harmonic]
    rw [← Nat.cast_succ,show (q-1).succ = q by omega]
  unfold growth
  rw [recH,mul_add (3:ℝ),mul_one_div,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- Uniform choice in a state-dependent subset. The rate accounts for the
reduced number of possible pivots in the conditional barrier estimate. -/
structure Rule (n : ℕ) where
  pivots : Finset (Fin n) → Store n → Finset (Fin n)
  rate : ℝ
  nn : 0 ≤ rate
  subset : ∀ V a, pivots V a ⊆ V
  many : ∀ V a, 3 * (V.card : ℝ) ≤ rate * (pivots V a).card
  law : Finset (Fin n) → Store n → (Store n → ℝ) → ℝ
  empty : ∀ a f, law ∅ a f = f a
  step : ∀ {V}, V.Nonempty → ∀ a f, law V a f =
    (∑ k ∈ pivots V a, ∑ t, prob (weights a.edges k) t *
      law (V.erase k) (a.step k t) f) / (pivots V a).card
  cap : ∀ V a f c, (∀ z, f z ≤ c) → law V a f ≤ c
  scale : ∀ V a c f, law V a (fun z => c * f z) = c * law V a f

def uniform (n : ℕ) : Rule n where
  pivots V _ := V
  rate := 3
  nn := by norm_num
  subset _ _ := Subset.rfl
  many _ _ := le_rfl
  law := Elim.run
  empty := run_empty
  step := unfold_run
  cap V a f c h := (run_mono (g := fun _ => c) (fun z _ => h z)).trans_eq (run_const V a c)
  scale := run_scale

def Rule.budget (R : Rule n) (q : ℕ) := Real.exp (R.rate * harmonic q)

theorem Rule.next (R : Rule n) (ne : V.Nonempty) (a : Store n) :
    R.budget (V.card-1) * (1 + 3 / (R.pivots V a).card) ≤ R.budget V.card := by
  have pos := card_pos.mpr ne
  have pos' : 0 < (V.card:ℝ) := by exact_mod_cast pos
  have le := R.many V a
  have hp : 0 < ((R.pivots V a).card:ℝ) := by
    by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos R.nn bad]
  have recH : harmonic V.card = harmonic (V.card - 1) + 1 / V.card := by
    conv_lhs => rw [← Nat.sub_add_cancel pos,harmonic]
    rw [← Nat.cast_succ,show (V.card-1).succ = V.card by omega]
  unfold budget
  rw [recH,mul_add R.rate,mul_one_div,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [add_comm]
  exact (add_le_add_left ((div_le_div_iff₀ hp pos').mpr le) 1).trans (Real.add_one_le_exp _)

/-- The comparison graph used for normalization can differ from the input
matrix. At termination, charge any remaining payoff to the barrier. -/
theorem Rule.stopped_bound (R : Rule n) {A : Mat n} (norm : Normalized G U) (light : Bounded G r a.edges)
    (hr : 0 < r) (hs : 1 ≤ s) (large : 16*s^2 ≤ r)
    (valid : Valid A l a E) (zero : ∀ k ∈ V, a.diag k = 0)
    (env : Envelope U a E) (sym : (comp U E).IsHermitian)
    (f : Store n → ℝ) (cap : ∀ z, f z ≤ Real.exp (s/2))
    (terminal : ∀ z o D, Valid A (o ++ l) z D → (∀ i, i ∈ o ↔ i ∈ V) →
      (comp U D).IsHermitian → Safe (comp U D) → f z ≤ barrier s (comp U D)) :
    R.law V a f ≤ R.budget V.card * barrier s (comp U E) := by
  induction V using Finset.strongInductionOn generalizing a l E with
  | _ V ih =>
    by_cases safe : Safe (comp U E)
    · rcases V.eq_empty_or_nonempty with rfl|ne
      · rw [R.empty,card_empty,Rule.budget,harmonic,mul_zero,Real.exp_zero,one_mul]
        exact terminal a [] E valid (by simp) sym safe
      rw [R.step ne]
      let b := fun k => avg (weights a.edges k)
        (fun t => barrier s (comp U (E + a.delta k t)))
      let c := R.budget (V.card-1)
      have nn : 0 ≤ c := (Real.exp_pos _).le
      refine le_trans (b := (∑ k ∈ R.pivots V a, c * b k) / (R.pivots V a).card) ?_ ?_
      · refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => ?_) (Nat.cast_nonneg _)
        have hk := R.subset V a hk
        unfold b
        rw [← Moment.scale]
        refine Moment.mono (weights_pos a.edges k) fun t => ?_
        have hv := valid.next k t
        have step := ih _ (erase_ssubset hk) (light.update k t) hv
        rw [card_erase_of_mem hk] at step
        apply step _ (env.next (zero k hk) t) (sym_next sym (zero k hk) t)
        · intro z o D tr mem
          apply terminal z (o ++ [k]) D (by simpa using tr)
          intro i
          simp only [List.mem_append,List.mem_singleton,mem,mem_erase]
          grind
        · intro i hi
          obtain ⟨h,mem⟩ := mem_erase.mp hi
          simpa [Store.step,h] using zero i mem
      rw [← mul_sum,mul_div_assoc]
      have hp : (R.pivots V a).Nonempty := by
        by_contra h
        have le := R.many V a
        rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at le
        linarith [show 0 < (V.card:ℝ) by exact_mod_cast card_pos.mpr ne]
      refine (mul_le_mul_of_nonneg_left
        (barrier_step norm light hr hs large (env.live safe) hp (fun i hi => zero i (R.subset V a hi)) sym) nn).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (R.next ne a) (barrier_nn _ _)
    · refine le_trans (R.cap V a f _ cap) ?_
      have := R.nn
      refine (barrier_bad sym hs safe).trans (le_mul_of_one_le_left (barrier_nn _ _) ?_)
      have h : 0 ≤ harmonic V.card := harmonic_mono (Nat.zero_le _)
      exact Real.one_le_exp (by positivity)

/-- The comparison graph used for normalization can differ from the input
matrix. At termination, charge any remaining payoff to the barrier. -/
theorem stopped_bound {A : Mat n} (norm : Normalized G U) (light : Bounded G r a.edges)
    (hr : 0 < r) (hs : 1 ≤ s) (large : 16*s^2 ≤ r)
    (valid : Valid A l a E) (zero : ∀ k ∈ V, a.diag k = 0)
    (env : Envelope U a E) (sym : (comp U E).IsHermitian)
    (f : Store n → ℝ) (cap : ∀ z, f z ≤ Real.exp (s/2))
    (terminal : ∀ z o D, Valid A (o ++ l) z D → (∀ i, i ∈ o ↔ i ∈ V) →
      (comp U D).IsHermitian → Safe (comp U D) → f z ≤ barrier s (comp U D)) :
    Elim.run V a f ≤ growth V.card * barrier s (comp U E) := by
  exact (uniform n).stopped_bound norm light hr hs large valid zero env sym f cap terminal

theorem stopped (norm : Normalized G U) (light : Bounded G r a.edges)
    (hr : 0 < r) (hs : 1 ≤ s) (large : 16*s^2 ≤ r)
    (valid : Valid G.lap l a E) (zero : ∀ k ∈ V, a.diag k = 0)
    (env : Envelope U a E) (sym : (comp U E).IsHermitian)
    (f : Store n → ℝ) (cap : ∀ z, f z ≤ Real.exp (s/2))
    (terminal : ∀ z o D, Valid G.lap (o ++ l) z D → (∀ i, i ∈ o ↔ i ∈ V) →
      Safe (comp U D) → f z = 0) :
    Elim.run V a f ≤ growth V.card * barrier s (comp U E) := by
  apply stopped_bound norm light hr hs large valid zero env sym f cap
  intro z o D v mem _ safe
  rw [terminal z o D v mem safe]
  exact barrier_nn _ _

def tailBound (n : ℕ) (s : ℝ) := (2*n : ℝ) * Real.exp (3 * harmonic n - s/2)

/-- The eigenvalue test covers every direction at once. The factor 2n
comes from the initial two traces and is outside the exponential. -/
theorem spectral_tail (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (hs : 1 ≤ s) (large : 16*s^2 ≤ r) :
    Elim.run (active n) (setup G d pos r hr)
      (fun z => failureIndicator (Accurate (system G d) z)) ≤ tailBound n s := by
  obtain ⟨U,norm,span⟩ := coordinates G d pos
  let A := grounded G d (fun i => (pos i).le)
  let f := fun z : Store (n+1) => failureIndicator (Accurate (system G d) z)
  have valid := start (split A r hr)
  rw [split_lap] at valid
  have sym : (comp U 0).IsHermitian := by rw [comp_zero]; exact isHermitian_zero
  have bound : Elim.run (active n) (setup G d pos r hr)
      (fun z => Real.exp (s/2) * f z) ≤ growth (active n).card * barrier s (comp U 0) := by
    apply stopped norm (split_bounded A r hr) hr hs large valid (fun _ _ => rfl)
      (start_envelope norm hr) sym
    · intro z
      apply mul_le_of_le_one_right (Real.exp_pos _).le
      unfold f failureIndicator
      split <;> norm_num
    intro z o D tr mem safe
    have small := safe_small norm span safe
    rw [restrict_grounded] at small
    have v : Valid A.lap o z D := by simpa using tr
    have good := (accurate_iff (v.completed G d pos mem).2.1).mpr small
    simp [f,failureIndicator,good]
  rw [run_scale,active_card,comp_zero,barrier,smul_zero,smul_zero,phi_zero] at bound
  rw [tailBound,Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  unfold growth f at bound
  linarith only [bound]

end
end GraphAlgorithms.Elim.MGF
