/-
  Concentration of the ideal one-sided sketch counts.
  The assumption on the two tails is marginal for each fixed edge.
  Reusing probes across different edges is allowed.
-/
import Algorithms.Cut.Common.Theory.FiniteSum
import Applications.Cut.Uniform.Analysis.Theory.Sketch
import Applications.Cut.Uniform.Analysis.Theory.RealSpec
import Mathlib.Probability.Moments.SubGaussian

noncomputable section
namespace UniformCut.Concentration
open MeasureTheory ProbabilityTheory CutCertificate
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J E : Type}

/-- If the expected fraction of bad probes is at most 1/3, then reaching
    even half is an upward deviation of at least n/6. -/
theorem one_side (js : List J) (nd : js.Nodup) (X : J → Ω → ℝ)
    (ind : iIndepFun X μ) (meas : ∀ j, Measurable (X j))
    (unit : ∀ j ω, X j ω ∈ Set.Icc (0:ℝ) 1)
    (small : ∀ j, (∫ ω, X j ω ∂μ) ≤ 1/3) :
    μ.real {ω | (js.length : ℝ) ≤ 2 * total js (fun j => X j ω)} ≤
      Real.exp (-(js.length:ℝ)/18) := by
  classical
  let m := fun j => ∫ ω, X j ω ∂μ
  let Y := fun j ω => X j ω - m j
  let s := js.toFinset
  have card : s.card = js.length := List.toFinset_card_of_nodup nd
  have ind' : iIndepFun Y μ :=
    ind.comp (fun j (t : ℝ) => t - m j) (fun j => measurable_id.sub_const _)
  have sub (j : J) : HasSubgaussianMGF (Y j) ((1/2 : ℝ≥0)^2) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (meas j).aemeasurable
      (Filter.Eventually.of_forall (unit j))
    simpa only [sub_zero, nnNorm_one] using h
  have tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind'
    (s := s) (c := fun _ => (1/2 : ℝ≥0)^2) (fun j _ => sub j)
    (show 0 ≤ (js.length : ℝ)/6 by positivity)
  have expected : ∑ j ∈ s, m j ≤ (js.length:ℝ)/3 := by
    calc
      _ ≤ ∑ _j ∈ s, (1:ℝ)/3 := Finset.sum_le_sum fun j _ => small j
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card]; ring
  have subevent :
      {ω | (js.length : ℝ) ≤ 2 * total js (fun j => X j ω)} ⊆
      {ω | (js.length : ℝ)/6 ≤ ∑ j ∈ s, Y j ω} := by
    intro ω hω
    change (js.length : ℝ) ≤ 2 * total js (fun j => X j ω) at hω
    rw [total_toFinset js nd] at hω
    change (js.length : ℝ) ≤ 2 * ∑ j ∈ s, X j ω at hω
    change (js.length : ℝ)/6 ≤ ∑ j ∈ s, (X j ω - m j)
    rw [Finset.sum_sub_distrib]
    linarith
  refine (measureReal_mono subevent).trans (tail.trans_eq ?_)
  congr 1
  rw [Finset.sum_const, card, nsmul_eq_mul]
  push_cast
  by_cases hn : (js.length : ℝ) = 0
  · simp [hn]
  · field_simp
    ring

/-- Count real-valued observations in one given bad region. -/
theorem many_bad (js : List J) (nd : js.Nodup) (X : J → Ω → ℝ)
    (ind : iIndepFun X μ) (meas : ∀ j, Measurable (X j))
    (B : Set ℝ) (borel : MeasurableSet B)
    (small : ∀ j, μ.real (X j ⁻¹' B) ≤ 1/3) :
    μ.real {ω | (js.length : ℝ) ≤
      2 * total js (fun j => B.indicator (fun _ => (1:ℝ)) (X j ω))} ≤
        Real.exp (-(js.length:ℝ)/18) := by
  classical
  let mark := B.indicator (fun _ => (1:ℝ))
  have mm : Measurable mark := measurable_const.indicator borel
  refine one_side js nd (fun j => mark ∘ X j)
    (ind.comp (fun _ => mark) (fun _ => mm)) (fun j => mm.comp (meas j)) ?_ ?_
  · intro j ω
    simp only [Function.comp_apply, mark, Set.indicator]
    split <;> simp
  · intro j
    have same : mark ∘ X j = (X j ⁻¹' B).indicator (fun _ => (1:ℝ)) := by
      ext ω
      simp only [Function.comp_apply, mark, Set.indicator, Set.mem_preimage]
    change (∫ ω, (mark ∘ X j) ω ∂μ) ≤ 1/3
    rw [same, integral_indicator_const _ ((meas j) borel)]
    simpa using small j

private theorem complement (js : List J) (a b : J → ℝ) (partition : ∀ j, a j + b j = 1)
    (not_bad : ¬ (js.length:ℝ) ≤ 2 * total js a) :
    total js (fun _ => (1:ℝ)) < 2 * total js b := by
  have h := congrArg (total js) (funext partition)
  rw [total_add, RealCut.count_list] at h
  rw [RealCut.count_list]
  linarith

/-- For each fixed edge the lower and upper tests are two different
    one-sided deviations. Neither a joint majority in the middle interval
    nor independence of the two tests is needed. -/
theorem tails (js : List J) (nd : js.Nodup) (X : J → Ω → ℝ) (L : ℝ)
    (ind : iIndepFun X μ) (meas : ∀ j, Measurable (X j))
    (low : ∀ j, μ.real {ω | 2 * X j ω < L} ≤ 1/3)
    (high : ∀ j, μ.real {ω | 2 * L < X j ω} ≤ 1/3) :
    μ.real {ω | ¬ Sketch.Tails js L (fun j => X j ω)} ≤
      2 * Real.exp (-(js.length:ℝ)/18) := by
  let lo := {x : ℝ | 2*x < L}
  let hi := {x : ℝ | 2*L < x}
  have ml : MeasurableSet lo :=
    measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  have mh : MeasurableSet hi := measurableSet_lt measurable_const measurable_id
  let bad := fun B : Set ℝ => {ω | (js.length:ℝ) ≤
    2 * total js (fun j => B.indicator (fun _ => (1:ℝ)) (X j ω))}
  have sub : {ω | ¬ Sketch.Tails js L (fun j => X j ω)} ⊆ bad lo ∪ bad hi := by
    intro ω fail
    by_contra outside
    have notlo : ω ∉ bad lo := fun h => outside (Or.inl h)
    have nothi : ω ∉ bad hi := fun h => outside (Or.inr h)
    apply fail
    constructor
    · apply complement js (fun j => lo.indicator (fun _ => (1:ℝ)) (X j ω)) _ _ notlo
      intro j
      by_cases test : L ≤ 2 * X j ω
      · have h : X j ω ∉ lo := not_lt.mpr test
        simp [h, test]
      · have h : X j ω ∈ lo := lt_of_not_ge test
        simp [h, test]
    · apply complement js (fun j => hi.indicator (fun _ => (1:ℝ)) (X j ω)) _ _ nothi
      intro j
      by_cases test : X j ω ≤ 2*L
      · have h : X j ω ∉ hi := not_lt.mpr test
        simp [h, test]
      · have h : X j ω ∈ hi := lt_of_not_ge test
        simp [h, test]
  have h₁ : μ.real (bad lo) ≤ Real.exp (-(js.length:ℝ)/18) := many_bad js nd X ind meas lo ml low
  have h₂ : μ.real (bad hi) ≤ Real.exp (-(js.length:ℝ)/18) := many_bad js nd X ind meas hi mh high
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- A union bound over the edges. The same probes may be used on every
    edge. The independence assumption is only across distinct probes. -/
theorem all_edges [Fintype E] (js : List J) (nd : js.Nodup) (X : E → J → Ω → ℝ)
    (L : E → ℝ)
    (ind : ∀ e, iIndepFun (X e) μ) (meas : ∀ e j, Measurable (X e j))
    (low : ∀ e j, μ.real {ω | 2 * X e j ω < L e} ≤ 1/3)
    (high : ∀ e j, μ.real {ω | 2 * L e < X e j ω} ≤ 1/3) :
    μ.real {ω | ∃ e, ¬ Sketch.Tails js (L e) (fun j => X e j ω)} ≤
      2 * (Fintype.card E:ℝ) * Real.exp (-(js.length:ℝ)/18) := by
  let fail := fun e => {ω | ¬ Sketch.Tails js (L e) (fun j => X e j ω)}
  have sub : {ω | ∃ e, ¬ Sketch.Tails js (L e) (fun j => X e j ω)} ⊆ ⋃ e, fail e := by
    intro ω h
    obtain ⟨e,he⟩ := h
    exact Set.mem_iUnion.mpr ⟨e,he⟩
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le fail).trans ?_)
  calc
    _ ≤ ∑ _e : E, 2 * Real.exp (-(js.length:ℝ)/18) := Finset.sum_le_sum fun e _ =>
      tails js nd (X e) (L e) (ind e) (meas e) (low e) (high e)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

variable {V : Type}

private theorem measurable_total (vs : List V) (f : V → Ω → ℝ)
    (hm : ∀ i, Measurable (f i)) :
    Measurable (fun ω => total vs (fun i => f i ω)) := by
  induction vs with
  | nil => exact measurable_const
  | cons v l ih => exact (hm v).add ih

/-- Absolute value of a fixed linear functional of the probe vector. -/
theorem measurable_sample (vs : List V) (src dst : E → V)
    (w c : E → ℝ) (P : V → V → ℝ) (e : E) :
    Measurable (fun g : V → ℝ => Sketch.sample src dst w c (Voltages.applyP vs P g) e) := by
  simp only [Sketch.linear_form]
  have hm : Measurable (fun g : V → ℝ => total vs
      (fun v => Sketch.signed (w e) (c e) (P (src e) v) (P (dst e) v) * g v)) :=
    measurable_total vs (fun v (g : V → ℝ) =>
      Sketch.signed (w e) (c e) (P (src e) v) (P (dst e) v) * g v)
      (fun v => measurable_const.mul (measurable_pi_apply v))
  have eq (x : ℝ) : mag x = |x| := by
    unfold mag
    split
    · exact (abs_of_nonpos (by assumption)).symm
    · exact (abs_of_pos (by linarith)).symm
  simp only [eq]
  exact continuous_abs.measurable.comp hm

/-- The full simultaneous bound for the computed estimates, including the
    permitted solve errors and optional uniform shifts. The only probabilistic
    inputs are independence across probe vectors, measurability, and the two
    scalar tail bounds on each exact linear functional. No measurability
    assumption on the adaptive solver is needed for this outer-measure bound. -/
theorem estimate_failure [Fintype E] [DecidableEq V]
    (vs : List V) (es : List E) (src dst : E → V)
    (w c load : E → ℝ) (P : V → V → ℝ)
    (js : List J) (nd : js.Nodup) (g : J → Ω → V → ℝ)
    (ind : iIndepFun g μ) (meas : ∀ j, Measurable (g j))
    (low : ∀ e j, μ.real {ω |
      2 * Sketch.sample src dst w c (Voltages.applyP vs P (g j ω)) e < load e} ≤ 1/3)
    (high : ∀ e j, μ.real {ω |
      2 * load e < Sketch.sample src dst w c (Voltages.applyP vs P (g j ω)) e} ≤ 1/3)
    (y r : J → Ω → V → ℝ) (shift : J → Ω → ℝ) (τ : ℝ)
    (unique : vs.Nodup) (allV : ∀ v, v ∈ vs)
    (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 0 < c e)
    (mix : Voltages.Resolvent es src dst w P)
    (raw : ∀ j ω i, Spectral.system vs es src dst w (y j ω) i = g j ω i + r j ω i)
    (tol : ∀ j ω, Spectral.dot vs (r j ω) (r j ω) ≤ τ*τ)
    (nonneg : 0 ≤ τ) (precision : ∀ e, w e * τ ≤ c e)
    (est : E → Ω → ℝ)
    (med : ∀ e ω, Sweep.Median js (fun j =>
      Sketch.sample src dst w c (fun v => y j ω v - shift j ω) e - est e ω)) :
    μ.real {ω | ∃ e, ¬(load e ≤ 2 * est e ω + 2 ∧ est e ω ≤ 2 * load e + 1)} ≤
      2 * (Fintype.card E:ℝ) * Real.exp (-(js.length:ℝ)/18) := by
  let F := fun e (z : V → ℝ) => Sketch.sample src dst w c (Voltages.applyP vs P z) e
  have mF : ∀ e, Measurable (F e) := measurable_sample vs src dst w c P
  let X := fun e j => F e ∘ g j
  have ii : ∀ e, iIndepFun (X e) μ := fun e => ind.comp (fun _ => F e) (fun _ => mF e)
  have mm : ∀ e j, Measurable (X e j) := fun e j => (mF e).comp (meas j)
  apply le_trans _ (all_edges js nd X load ii mm low high)
  refine measureReal_mono ?_
  intro ω h
  obtain ⟨e,bad⟩ := h
  refine ⟨e, ?_⟩
  intro tails
  have err := Sketch.samples vs es src dst w c P (fun j => g j ω)
    (fun j => y j ω) (fun j => r j ω) (fun j => shift j ω) τ unique allV hw hc
    mix (fun j => raw j ω) (fun j => tol j ω) nonneg precision e
  exact bad (Sketch.median_bound js (load e) (est e ω) (fun j => X e j ω)
    (fun j => Sketch.sample src dst w c (fun v => y j ω v - shift j ω) e)
    tails err (med e ω))

/-- The target failure budget is reached with logarithmically many probes. -/
theorem budget (m n : ℕ) (δ : ℝ) (positive : 0 < δ)
    (enough : 18 * Real.log (2 * (m:ℝ) / δ) ≤ (n:ℝ)) :
    2 * (m:ℝ) * Real.exp (-(n:ℝ)/18) ≤ δ := by
  by_cases hm : m = 0
  · simp [hm, positive.le]
  have mp : 0 < 2 * (m:ℝ) / δ := by positivity
  have h := Real.exp_le_exp.mpr
    (show Real.log (2 * (m:ℝ) / δ) ≤ (n:ℝ)/18 by linarith)
  rw [Real.exp_log mp] at h
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm δ]
  exact (div_le_iff₀ positive).mp h

end UniformCut.Concentration
