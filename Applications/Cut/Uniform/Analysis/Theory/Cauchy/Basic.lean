/-
  Specify the standard Cauchy law by the two scalar identities used here.
  No construction of a measure with both identities is assumed by the
  deterministic cut theorem.
-/
import Applications.Cut.Uniform.Analysis.Theory.Concentration
import Algorithms.Cut.Common.Theory.FiniteSum
import Applications.Cut.Uniform.Analysis.Theory.Stability
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace UniformCut.RealCut
open MeasureTheory ProbabilityTheory CutCertificate

variable {Ω V E J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν]

structure StandardCauchy (ν : Measure ℝ) : Prop where
  cdf : ∀ a : ℝ, 0 ≤ a → ν.real {z | |z| ≤ a} = 2 * Real.arctan a / Real.pi
  characteristic : ∀ t : ℝ, charFun ν t = Complex.exp (-(↑|t| : ℂ))

/-- Trigonometric addition gives 3 arctan(1/2) < π/2. -/
theorem third (h : StandardCauchy ν) :
    ν.real {z | |z| ≤ 1/2} ≤ 1/3 ∧ ν.real {z | 2 < |z|} ≤ 1/3 := by
  have a := Real.arctan_add (show (1:ℝ)/2*(1/2) < 1 by norm_num)
  rw [show ((1:ℝ)/2+1/2)/(1-1/2*(1/2)) = 4/3 by norm_num] at a
  have b := Real.arctan_add_arctan_lt_pi_div_two (show (4:ℝ)/3*(1/2) < 1 by norm_num)
  have c := Real.arctan_inv_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [inv_eq_one_div] at c
  have m : MeasurableSet {z : ℝ | |z| ≤ 2} := measurableSet_le continuous_abs.measurable measurable_const
  have eq : {z : ℝ | 2 < |z|} = {z : ℝ | |z| ≤ 2}ᶜ := by ext z; simp
  rw [h.cdf _ (by norm_num), eq, measureReal_compl m, show ν.real Set.univ = 1 by simp, h.cdf _ (by norm_num)]
  constructor
  · apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  · rw [sub_le_comm]
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith

omit [IsProbabilityMeasure μ] in
theorem scaled_tails (h : StandardCauchy ν) {Y : Ω → ℝ} (meas : Measurable Y)
    {L : ℝ} (nn : 0 ≤ L) (law : μ.map Y = ν.map (fun z => L * z)) :
    μ.real {ω | 2 * |Y ω| < L} ≤ 1/3 ∧ μ.real {ω | 2 * L < |Y ω|} ≤ 1/3 := by
  have lin : Measurable (fun z : ℝ => L * z) := measurable_const.mul measurable_id
  have lo : MeasurableSet {z : ℝ | 2 * |z| < L} :=
    measurableSet_lt (measurable_const.mul continuous_abs.measurable) measurable_const
  have hi : MeasurableSet {z : ℝ | 2 * L < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  change μ.real (Y ⁻¹' {z | 2 * |z| < L}) ≤ 1/3 ∧ μ.real (Y ⁻¹' {z | 2 * L < |z|}) ≤ 1/3
  rw [← map_measureReal_apply meas lo, ← map_measureReal_apply meas hi, law,
    map_measureReal_apply lin lo, map_measureReal_apply lin hi]
  constructor
  · refine le_trans (measureReal_mono ?_) (third h).1
    intro z hz
    change 2 * |L*z| < L at hz
    rw [abs_mul, abs_of_nonneg nn] at hz
    change |z| ≤ 1/2
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_left bad.le nn]
  · refine le_trans (measureReal_mono ?_) (third h).2
    intro z hz
    change 2 * L < |L*z| at hz
    rw [abs_mul, abs_of_nonneg nn] at hz
    change 2 < |z|
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_left bad nn]

variable [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
  {x : Walk V E ℝ} {lam load : E → ℝ}

/-- Reduce the two edge events to the two scalar Cauchy tails. -/
theorem edge_tails (G : Graph vs es src dst) (valid : Valid vs es src dst (ell vs) lam load x)
    (h : StandardCauchy ν) (X : Ω → V → ℝ) (meas : Measurable X)
    (indep : iIndepFun (fun i ω => X ω i) μ) (coord : ∀ i, μ.map (fun ω => X ω i) = ν)
    (e : E) :
    let Y := fun ω => Sketch.sample src dst x.w x.c (Voltages.applyP vs x.P (X ω)) e
    μ.real {ω | 2 * Y ω < load e} ≤ 1/3 ∧ μ.real {ω | 2 * load e < Y ω} ≤ 1/3 := by
  let a := fun i => Sketch.signed (x.w e) (x.c e) (x.P (src e) i) (x.P (dst e) i)
  have mz (xs : List V) : Measurable (fun ω => total xs (fun i => a i * X ω i)) := by
    induction xs with
    | nil => exact measurable_const
    | cons i xs ih => exact (measurable_const.mul ((measurable_pi_apply i).comp meas)).add ih
  have scale : total vs (fun i => |a i|) = load e := by
    simp only [← mag_eq_abs]
    exact Sketch.scale vs src dst x.w x.c x.tv load x.P e (valid.capPos e)
      (valid.ratePos e).le (valid.loads e) (valid.variation e)
  have law := cauchy_projection vs G.ndV indep coord h.characteristic a
  rw [scale] at law
  have nn : 0 ≤ load e := by
    rw [← scale]
    exact CutCertificate.total_nonneg vs _ (fun i => abs_nonneg _)
  simpa only [Sketch.linear_form, mag_eq_abs, a] using scaled_tails h (mz vs) nn law

/-- One fixed walk, arbitrary dependence between edges, fresh independent
    probe vectors. A failure is a missing one-sided majority on some edge. -/
theorem cauchy_sketch [Fintype E]
    (G : Graph vs es src dst) (valid : Valid vs es src dst (ell vs) lam load x)
    (h : StandardCauchy ν) (js : List J) (nd : js.Nodup)
    (X : J → Ω → V → ℝ) (meas : ∀ j, Measurable (X j)) (fresh : iIndepFun X μ)
    (indep : ∀ j, iIndepFun (fun i ω => X j ω i) μ)
    (coord : ∀ j i, μ.map (fun ω => X j ω i) = ν) :
    μ.real {ω | ∃ e, ¬ Sketch.Tails js (load e)
      (fun j => Sketch.sample src dst x.w x.c (Voltages.applyP vs x.P (X j ω)) e)} ≤
      2 * (Fintype.card E:ℝ) * Real.exp (-(js.length:ℝ)/18) := by
  let f := fun e (z : V → ℝ) => Sketch.sample src dst x.w x.c (Voltages.applyP vs x.P z) e
  have mf : ∀ e, Measurable (f e) := Concentration.measurable_sample vs src dst x.w x.c x.P
  have b := fun e j => edge_tails G valid h (X j) (meas j) (indep j) (coord j) e
  exact Concentration.all_edges js nd (fun e j => f e ∘ X j) load
    (fun e => fresh.comp (fun _ => f e) (fun _ => mf e))
    (fun e j => (mf e).comp (meas j)) (fun e j => (b e j).1) (fun e j => (b e j).2)

end UniformCut.RealCut
