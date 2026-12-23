/-
Backward integration of a sequence of adaptive calls. A fresh draw is
exposed at a time, before any inner choices are made. Measurability is
needed only for the *final* event whose probability is bounded.
-/
import Applications.Cut.Uniform.Trials.Theory.Tape
import Applications.Cut.Uniform.Experiment.Theory.Draws

noncomputable section
namespace UniformCut.Tape
open MeasureTheory Sides CutCertificate Observed RealCut
open scoped ENNReal
variable {D V E I S : Type} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]

theorem measurable_refresh (k : ℕ) :
    Measurable (fun x : D × (ℕ → D) => Function.update x.2 k x.1) :=
  (measurable_update' (X := fun _ : ℕ => D) (a := k)).comp measurable_swap

/-- Resampling a single tape coordinate preserves the tape law. -/
theorem refresh (ν : Measure D) [IsProbabilityMeasure ν] (k : ℕ) :
    (ν.prod (tapeLaw ν)).map (fun x => Function.update x.2 k x.1) = tapeLaw ν := by
  apply Measure.eq_infinitePi
  intro s t mt
  rw [Measure.map_apply (measurable_refresh k) (MeasurableSet.pi (Finset.countable_toSet s) (fun i hi => mt i hi))]
  by_cases mem : k ∈ s
  · have eq : (fun x : D × (ℕ → D) => Function.update x.2 k x.1) ⁻¹' Set.pi (↑s) t =
        (t k) ×ˢ Set.pi (↑(s.erase k)) t := by
      ext x
      change (∀ i ∈ s, Function.update x.2 k x.1 i ∈ t i) ↔
        x.1 ∈ t k ∧ ∀ i ∈ s.erase k, x.2 i ∈ t i
      constructor
      · intro h
        refine ⟨by simpa using h k mem,?_⟩
        intro i hi
        obtain ⟨ne,yes⟩ := Finset.mem_erase.mp hi
        simpa [Function.update_of_ne ne] using h i yes
      · rintro ⟨a,b⟩ i hi
        by_cases h : i = k
        · subst i; simpa using a
        · rw [Function.update_of_ne h]
          exact b i (Finset.mem_erase.mpr ⟨h,hi⟩)
    rw [eq, Measure.prod_prod, tapeLaw, Measure.infinitePi_pi _ (s := s.erase k)
      (t := t) (fun i hi => mt i (Finset.mem_of_mem_erase hi))]
    exact Finset.mul_prod_erase s (fun i => ν (t i)) mem
  · have eq : (fun x : D × (ℕ → D) => Function.update x.2 k x.1) ⁻¹' Set.pi (↑s) t =
        Set.univ ×ˢ Set.pi (↑s) t := by
      ext x
      change (∀ i ∈ s, Function.update x.2 k x.1 i ∈ t i) ↔
        x.1 ∈ Set.univ ∧ ∀ i ∈ s, x.2 i ∈ t i
      have ne : ∀ i ∈ s, i ≠ k := fun i hi eq => mem (eq ▸ hi)
      refine ⟨fun h => ⟨Set.mem_univ _,?_⟩,fun h i hi => ?_⟩
      · intro i hi; simpa only [Function.update_of_ne (ne i hi)] using h i hi
      · rw [Function.update_of_ne (ne i hi)]; exact h.2 i hi
    rw [eq, Measure.prod_prod, measure_univ, one_mul, tapeLaw, Measure.infinitePi_pi _ (s := s) (t := t) (fun i hi => mt i hi)]

/-- When the first draw is outside a small exceptional set, the remaining
    tape has failure probability at most r. Neither the exceptional set nor
    the rule for choosing the next state needs to be measurable. -/
theorem expose (k : ℕ) (bad : Set (ℕ → D)) (meas : MeasurableSet bad)
    (exceptional : Set D) (r : ℝ) (nn : 0 ≤ r)
    (step : ∀ d, d ∉ exceptional →
      (tapeLaw ν).real {t | Function.update t k d ∈ bad} ≤ r) :
    (tapeLaw ν).real bad ≤ r + ν.real exceptional := by
  let f := fun x : D × (ℕ → D) => Function.update x.2 k x.1
  have cover : (tapeLaw ν) bad ≤ ENNReal.ofReal r + ν exceptional := by
    calc
      (tapeLaw ν) bad = ((ν.prod (tapeLaw ν)).map f) bad := by rw [show _ = tapeLaw ν from refresh ν k]
      _ = ∫⁻ d, (tapeLaw ν) (Prod.mk d ⁻¹' (f ⁻¹' bad)) ∂ν := by
        rw [Measure.map_apply (measurable_refresh k) meas, Measure.prod_apply
          (meas.preimage (measurable_refresh k))]
      _ ≤ ∫⁻ d, ENNReal.ofReal r + exceptional.indicator 1 d ∂ν := by
        apply lintegral_mono
        intro d
        dsimp only
        by_cases h : d ∈ exceptional
        · rw [Set.indicator_of_mem h, Pi.one_apply]
          exact le_trans prob_le_one (le_add_self)
        · rw [Set.indicator_of_notMem h, add_zero]
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nn).mpr (step d h)
      _ ≤ ENNReal.ofReal r + ν exceptional := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add le_rfl (lintegral_indicator_one_le _)
  have le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,measure_ne_top _ _⟩) cover
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.toReal_ofReal nn] at le

/-- An adaptive union bound requiring no measurable structure on S. At each
    state, a fresh draw is dangerous with outer probability at most δ. If a
    measurable final event requires a dangerous draw during one of the N
    calls, that event has probability at most Nδ. -/
theorem adaptive (danger : S → D → Prop) (δ : ℝ) (nn : 0 ≤ δ)
    (each : ∀ s, ν.real {d | danger s d} ≤ δ)
    (N : ℕ) (plans : (ℕ → D) → ℕ → S)
    (causal : ∀ d d' k, (∀ j, k < j → j < N → d j = d' j) → plans d k = plans d' k)
    (bad : Set (ℕ → D)) (meas : MeasurableSet bad)
    (safe : ∀ d, (∀ i, i < N → ¬ danger (plans d i) (d i)) → d ∉ bad) :
    (tapeLaw ν).real bad ≤ N * δ := by
  induction N generalizing bad plans with
  | zero =>
    have empty : bad = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun d => safe d fun i hi => False.elim (by omega))
    simp [empty]
  | succ k ih =>
    have nonempty : Nonempty D := by
      by_contra empty
      have eq : (Set.univ : Set D) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun d _ => empty ⟨d⟩)
      have one := measure_univ (μ := ν)
      rw [eq,measure_empty] at one
      exact zero_ne_one one
    let x : D := Classical.choice nonempty
    let s := plans (fun _ => x) k
    have same (t : ℕ → D) : plans t k = s :=
      causal t (fun _ => x) k (fun _ _ _ => by omega)
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans (expose k bad meas {d | danger s d} (k*δ) (by positivity) ?_)
      (add_le_add le_rfl (each s))
    intro d good
    let fix := fun t : ℕ → D => Function.update t k d
    refine ih (fun t => plans (fix t)) ?_ {t | fix t ∈ bad}
      (meas.preimage (measurable_update_left (X := fun _ : ℕ => D) (a := k) (x := d))) ?_
    · intro t t' j agree
      apply causal
      intro i lt hi
      by_cases he : i = k
      · subst i; simp [fix]
      · simpa only [fix,Function.update_of_ne he] using agree i lt (by omega)
    · intro t all
      apply safe (fix t)
      intro i hi
      by_cases he : i = k
      · subst i
        rw [same]
        simpa only [fix,Function.update_self] using! good
      · rw [show fix t i = t i from Function.update_of_ne he d t]
        exact all i (by omega)

variable [DecidableEq V] [Fintype E] {vs : List V} {es : List E} {src dst : E → V}

theorem backward (G : Graph vs es src dst) (p : Experiment D V) (draw : Sampling p ν)
    (a B : ℝ) (ha : 0 ≤ a) (hb : 0 < B)
    (margin : 2^p.steps * B + 4^p.steps * (4*p.τ) ≤ 3^p.steps * a)
    (N : ℕ) (plans : (ℕ → D) → ℕ → Plan G)
    (causal : ∀ d d' k, (∀ j, k < j → j < N → d j = d' j) → plans d k = plans d' k)
    (bad : Set (ℕ → D)) (meas : MeasurableSet bad)
    (safe : ∀ d, (∀ i, i < N → ¬ Unsafe (plans d i) p (d i)) → d ∉ bad) :
    (tapeLaw ν).real bad ≤ N * failureBudget vs.length (Fintype.card E) p a B := by
  refine adaptive (fun s : Plan G => Unsafe s p) _ (by unfold failureBudget; positivity)
    ?_ N plans causal bad meas safe
  intro s
  exact le_trans (measureReal_mono (fun d h => unsafe_bad s p d h))
    (one_call s draw ha hb margin)

variable [DecidableEq E] {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

/-- A deterministic policy and output function exist for all draw tapes.
    Every measurable subset of the error event has the advertised bound.
    If the error event is measurable, instantiate bad with that event. -/
theorem sampled (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ Z : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst Z)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K)
    (p : Experiment D V) (draw : Sampling p ν) (tol : 0 ≤ p.τ) (a B : ℝ)
    (ha : 0 ≤ a) (hb : 0 < B)
    (margin : 2^p.steps * B + 4^p.steps * (4*p.τ) ≤ 3^p.steps * a) :
    ∃ (i : I) (plans : (ℕ → D) → ℕ → Plan G) (out : (ℕ → D) → Option (Side ℝ vs)),
      (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
          value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
      (∀ d d' k, (∀ j, k < j → j < limit es is K → d j = d' j) → plans d k = plans d' k) ∧
      (∀ d d', (∀ j, j < limit es is K → d j = d' j) → out d = out d') ∧
      (∀ d, Program G (Clipping.clip vs es t u) is test K i p id
        (fun j => (plans d j,d j)) (out d)) ∧
      ∀ bad : Set (ℕ → D), MeasurableSet bad →
        (∀ d, d ∈ bad → ¬ Success vs es src dst u F (out d)) →
        (tapeLaw ν).real bad ≤ limit es is K * failureBudget vs.length (Fintype.card E) p a B := by
  obtain ⟨i,best,safe⟩ := safe_run G n conn hu cert is test K ne allI hK cov
  obtain ⟨plans,out,causal,bounded,run⟩ := program_exists G n conn (Clipping.positive cert)
    is test K allI hK i p tol
  refine ⟨i,plans,out,best,causal,bounded,run,?_⟩
  intro bad meas fails
  refine backward G p draw a B ha hb margin _ plans causal bad meas ?_
  intro d good failed
  exact fails d failed (safe _ _ (replay (run d)) good)

end UniformCut.Tape
