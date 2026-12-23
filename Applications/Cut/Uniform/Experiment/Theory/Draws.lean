/-
  Product realization of a fresh draw and simultaneous bounds on the
  magnitudes of the random right hand sides. Only the scalar Cauchy law
  is supplied as an input to the construction.
-/
import Applications.Cut.Uniform.Experiment.Theory.Sampled
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace UniformCut.Observed
open RealCut MeasureTheory ProbabilityTheory Spectral

variable {V D Ω ι A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- Coordinates of a measure-preserving map into a product. -/
theorem product_coordinates {m : Measure A} [IsProbabilityMeasure m] {X : Ω → ι → A}
    (law : MeasurePreserving X μ (Measure.infinitePi (fun _ => m))) :
    (∀ i, MeasurePreserving (fun ω => X ω i) μ m) ∧
    iIndepFun (fun i ω => X ω i) μ := by
  have coord (i : ι) : MeasurePreserving (fun ω => X ω i) μ m :=
    (measurePreserving_eval_infinitePi (fun _ : ι => m) i).comp law
  refine ⟨coord, (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (coord i).measurable)).mpr ?_⟩
  simp_rw [fun i => (coord i).map_eq]
  exact law.map_eq

/-- One Gaussian vector and a sequence of Cauchy vectors. Only the
    explicitly requested initial segment of probes is ever used. -/
abbrev Draw (V : Type) := (V → ℝ) × (ℕ → V → ℝ)

def drawLaw (V : Type) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Measure (Draw V) :=
  (Measure.infinitePi (fun _ : V => gaussianReal 0 1)).prod
    (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : V => ρ)))

instance drawLaw_probability : IsProbabilityMeasure (drawLaw V ρ) := by
  unfold drawLaw
  infer_instance

def probes (V : Type) (q J : ℕ) (τ : ℝ) : Experiment (Draw V) V :=
  ⟨Prod.fst, fun j d => d.2 j, List.range q, J, τ⟩

theorem sampling (h : StandardCauchy ρ) (V : Type) (q J : ℕ) (τ : ℝ) :
    Sampling (probes V q J τ) (drawLaw V ρ) := by
  have normal : MeasurePreserving Prod.fst (drawLaw V ρ)
      (Measure.infinitePi (fun _ : V => gaussianReal 0 1)) := measurePreserving_fst
  have batch : MeasurePreserving Prod.snd (drawLaw V ρ)
      (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : V => ρ))) :=
    measurePreserving_snd
  obtain ⟨coord,ind⟩ := product_coordinates normal
  obtain ⟨per,ind'⟩ := product_coordinates batch
  have rows := fun j => product_coordinates (per j)
  exact ⟨fun i => (coord i).map_eq, ind, List.nodup_range, fun j => (per j).measurable, ind',
    fun j => (rows j).2, ρ, inferInstance, h, fun j i => ((rows j).1 i).map_eq⟩

theorem cauchy_large (h : StandardCauchy ρ) {B : ℝ} (hb : 0 < B) :
    ρ.real {x | B < |x|} ≤ 1/B := by
  have short := Real.le_tan (Real.arctan_nonneg.mpr (inv_nonneg.mpr hb.le))
    (Real.arctan_lt_pi_div_two B⁻¹)
  rw [Real.tan_arctan, Real.arctan_inv_of_pos hb] at short
  have m : MeasurableSet {z : ℝ | |z| ≤ B} := measurableSet_le continuous_abs.measurable measurable_const
  have eq : {z : ℝ | B < |z|} = {z : ℝ | |z| ≤ B}ᶜ := by ext z; simp
  rw [eq,measureReal_compl m,show ρ.real Set.univ = 1 by simp,h.cdf _ hb.le,
    one_div, sub_le_comm]
  apply (le_div_iff₀ Real.pi_pos).mpr
  linarith [mul_le_mul_of_nonneg_left Real.two_le_pi (inv_nonneg.mpr hb.le)]

variable [MeasurableSpace D] {p : Experiment D V} {ν : Measure D} [IsProbabilityMeasure ν]

/-- Right hand sides of the actual, finite batch before centering. -/
def Oversized (p : Experiment D V) (B : ℝ) (d : D) : Prop :=
  ∃ i : V, B < |p.start d i| ∨ ∃ j ∈ p.js, B < |p.probes j d i|

theorem power_large (draw : Sampling p ν) (i : V) {B : ℝ} (hb : 0 < B) :
    ν.real {d | B < |p.start d i|} ≤ 1 / B^2 := by
  let Q := fun d => dot [i] (p.start d) (p.start d)
  obtain ⟨finite,mean⟩ := gaussian_norm [i] draw.normal
  have avg : (∫ d, Q d ∂ν) = 1 := by simpa [Q] using mean
  have markov : ν.real {d | B^2 ≤ Q d} ≤ 1 / B^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all ν (fun d => square_nonneg [i] (p.start d))) finite _).trans_eq avg
  refine le_trans (measureReal_mono ?_) markov
  intro d hd
  change B < |p.start d i| at hd
  change B^2 ≤ Q d
  simpa [Q,dot,CutCertificate.total,sq_abs,←sq] using
    pow_le_pow_left₀ hb.le hd.le 2

theorem sketch_large (draw : Sampling p ν) (i : V) {B : ℝ} (hb : 0 < B) :
    ν.real {d | ∃ j ∈ p.js, B < |p.probes j d i|} ≤ p.js.length * (1 / B) := by
  obtain ⟨ρ,inst,h,coord⟩ := draw.scalar
  let bad := fun j => {d | B < |p.probes j d i|}
  have per (j : ℕ) : ν.real (bad j) ≤ 1 / B := by
    have meas : Measurable (fun d => p.probes j d i) := (measurable_pi_apply i).comp (draw.meas j)
    have m : MeasurableSet {z : ℝ | B < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    change ν.real ((fun d => p.probes j d i) ⁻¹' {z | B < |z|}) ≤ _
    rw [← map_measureReal_apply meas m, coord j i]
    exact cauchy_large h hb
  have sub : {d | ∃ j ∈ p.js, B < |p.probes j d i|} ⊆ ⋃ j ∈ p.js.toFinset, bad j := by
    rintro d ⟨j,hj,h⟩
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hj,h⟩⟩
  refine le_trans (measureReal_mono sub (measure_ne_top _ _)) ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum (fun j _ => per j)) ?_
  rw [Finset.sum_const, List.toFinset_card_of_nodup draw.nd, nsmul_eq_mul]

theorem oversized [Fintype V] (draw : Sampling p ν) {B : ℝ} (hb : 1 ≤ B) :
    ν.real {d | Oversized p B d} ≤ (Fintype.card V : ℝ) * (1 + p.js.length) / B := by
  have pos : 0 < B := by linarith
  let bad := fun i => {d | B < |p.start d i|} ∪ {d | ∃ j ∈ p.js, B < |p.probes j d i|}
  have each (i : V) : ν.real (bad i) ≤ 1 / B + p.js.length * (1 / B) := by
    have g : 1 / B^2 ≤ 1 / B := one_div_le_one_div_of_le pos (by nlinarith)
    exact (measureReal_union_le _ _).trans
      (add_le_add ((power_large draw i pos).trans g) (sketch_large draw i pos))
  have sub : {d | Oversized p B d} ⊆ ⋃ i, bad i := fun _ h => Set.mem_iUnion.mpr h
  refine le_trans (measureReal_mono sub (measure_ne_top _ _)) ((measureReal_iUnion_fintype_le _).trans ?_)
  refine le_trans (Finset.sum_le_sum (fun i _ => each i)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Independent draws for as many successive calls as necessary. -/
def tapeLaw (ν : Measure D) [IsProbabilityMeasure ν] : Measure (ℕ → D) :=
  Measure.infinitePi (fun _ => ν)

instance tapeLaw_probability : IsProbabilityMeasure (tapeLaw ν) := by
  unfold tapeLaw
  infer_instance

/-- The caller may inspect all earlier draws, which in the countdown
    convention have strictly larger labels. Measurable nonanticipation
    suffices for the exact product-law hypothesis in Observed.sampled. -/
theorem fresh_tape {S : Type} [MeasurableSpace S]
    (ν : Measure D) [IsProbabilityMeasure ν] (k N : ℕ) (F : (ℕ → D) → S)
    (mF : Measurable F) (causal : ∀ d d', (∀ i, k < i → i < N → d i = d' i) → F d = F d') :
    ∃ σ : Measure S, IsProbabilityMeasure σ ∧
      (tapeLaw ν).map (fun d => (F d, d k)) = σ.prod ν := by
  classical
  let J := Finset.Ico (k+1) N
  let K : Finset ℕ := {k}
  have separate : Disjoint J K := by
    refine Finset.disjoint_left.mpr ?_
    intro i past right
    have h := (Finset.mem_Ico.mp past).1
    have eq : i = k := Finset.mem_singleton.mp right
    omega
  obtain ⟨d₀⟩ : Nonempty D := by
    by_contra! empty
    have h : ν Set.univ = 0 := by
      rw [show (Set.univ : Set D) = ∅ by ext a; exact isEmptyElim a,measure_empty]
    simp at h
  let fill := fun (x : J → D) (i : ℕ) => if h : i ∈ J then x ⟨i,h⟩ else d₀
  have mf : Measurable fill := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ J
    · simp only [fill,dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [fill,dite_eq_right h]
      exact measurable_const
  have project : (F ∘ fill) ∘ (fun (d : ℕ → D) (i : J) => d i) = F := by
    funext d
    apply causal
    intro i ki ni
    have hi : i ∈ J := Finset.mem_Ico.mpr ⟨ki,ni⟩
    simp [fill,hi]
  have law : MeasurePreserving (fun d : ℕ → D => d) (tapeLaw ν)
      (Measure.infinitePi (fun _ : ℕ => ν)) := MeasurePreserving.id _
  obtain ⟨per,ii⟩ := product_coordinates law
  have ii' := ii.indepFun_finset J K separate (fun j => (per j).measurable)
  have pair := ii'.comp (mF.comp mf) (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : K))
  rw [project] at pair
  refine ⟨(tapeLaw ν).map F, inferInstance, ?_⟩
  have eq := (indepFun_iff_map_prod_eq_prod_map_map mF.aemeasurable
    (per k).measurable.aemeasurable).mp pair
  rw [(per k).map_eq] at eq
  exact eq

end UniformCut.Observed
