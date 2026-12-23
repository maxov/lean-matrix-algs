/-
  One call of the noisy Gaussian power test. The slow direction is chosen
  using the fixed walk before sampling. The same event certifies the sweep
  for every approximate trajectory satisfying the residual bounds.
-/
import Algorithms.Cut.Common.Theory.FiniteSum
import Applications.Cut.Uniform.Spectral.Theory.Eigen
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace UniformCut.RealCut

open CutCertificate Spectral Voltages MeasureTheory ProbabilityTheory Set

variable {Ω V E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {vs : List V} {es : List E} {src dst : E → V}

private theorem gaussian_measurable {Z : Ω → ℝ} (law : μ.map Z = gaussianReal 0 1) :
    AEMeasurable Z μ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  by_contra h
  have hμ : μ ≠ 0 := by
    intro hz
    rw [hz, Measure.map_zero] at law
    exact NeZero.ne _ law.symm
  rw [Measure.map_of_not_aemeasurable_of_ne_zero h hμ] at law
  have e := congrArg (fun m : Measure ℝ => m {Classical.ofNonempty}) law
  simp at e

/-- The density of a standard normal variable never exceeds 1/2. -/
theorem density_half (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1/2 := by
  have p : 2 ≤ Real.sqrt (2*Real.pi) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.two_le_pi])
  have b : 1 / Real.sqrt (2*Real.pi) ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num) p
  have exp : Real.exp (-(x^2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [one_div] at b
  exact (mul_le_of_le_one_right (by positivity) exp).trans b

/-- The small ball bound holds for closed intervals, including a = 0. -/
theorem small_ball {Z : Ω → ℝ} (law : μ.map Z = gaussianReal 0 1)
    (a : ℝ) (ha : 0 ≤ a) : μ.real {ω | |Z ω| ≤ a} ≤ a := by
  have hm : AEMeasurable Z μ := by
    exact gaussian_measurable law
  have hset : {ω | |Z ω| ≤ a} = Z ⁻¹' (Icc (-a) a) := by
    ext ω
    change |Z ω| ≤ a ↔ -a ≤ Z ω ∧ Z ω ≤ a
    exact abs_le
  have hn : 0 ≤ ∫ x in Icc (-a) a, gaussianPDFReal 0 1 x :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [hset, measureReal_def, ←Measure.map_apply_of_aemeasurable hm measurableSet_Icc,
      law, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal hn]
  calc
    _ ≤ ∫ _ : ℝ in Icc (-a) a, (1/2:ℝ) :=
      setIntegral_mono (integrable_gaussianPDFReal _ _).integrableOn
        (integrableOn_const (by rw [Real.volume_Icc]; finiteness)) density_half
    _ = a := by
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
      ring

variable [IsProbabilityMeasure μ]

/-- Markov on the squared length, with no independence needed between the
    projection and the squared length. -/
theorem projection_miss {Z Q : Ω → ℝ} (law : μ.map Z = gaussianReal 0 1)
    (nn : ∀ ω, 0 ≤ Q ω) (hQ : Integrable Q μ)
    {N : ℝ} (moment : (∫ ω, Q ω ∂μ) ≤ N)
    {a B τ : ℝ} {J : ℕ} (ha : 0 ≤ a) (hb : 0 < B)
    (margin : 2^J * B + 4^J * (4*τ) ≤ 3^J * a) :
    μ.real {ω | 3^J * |Z ω| ≤ 2^J * Real.sqrt (Q ω) + 4^J * (4*τ)} ≤
      a + N / B^2 := by
  have markov : μ.real {ω | B^2 ≤ Q ω} ≤ N / B^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nn) hQ (B^2)).trans moment
  refine le_trans (measureReal_mono ?_) <|
    (measureReal_union_le _ _).trans (add_le_add (small_ball law a ha) markov)
  intro ω h
  change 3^J * |Z ω| ≤ 2^J * Real.sqrt (Q ω) + 4^J * (4*τ) at h
  by_cases s : B^2 ≤ Q ω
  · exact Or.inr s
  · have root : Real.sqrt (Q ω) ≤ B := Real.sqrt_le_iff.mpr ⟨hb.le, le_of_not_ge s⟩
    left
    change |Z ω| ≤ a
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (3:ℝ)^J)).mp
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ (2:ℝ)^J)) (le_refl (4^J * (4*τ)))).trans margin)

omit [IsProbabilityMeasure μ] in
private theorem normal_sq {X : Ω → ℝ} (law : μ.map X = gaussianReal 0 1) :
    Integrable (fun ω => X ω * X ω) μ ∧ (∫ ω, X ω * X ω ∂μ) = 1 := by
  have hm : AEMeasurable X μ := by
    exact gaussian_measurable law
  have one : (∫ ω, X ω * X ω ∂μ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one, sq] at h
    rw [← integral_map hm (f:=fun x => x*x) (by fun_prop),law]
    exact h
  refine ⟨?_,one⟩
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans one)

/-- Moment calculation from the coordinate laws alone. -/
theorem gaussian_norm (xs : List V) {X : Ω → V → ℝ}
    (coord : ∀ i, μ.map (fun ω => X ω i) = gaussianReal 0 1) :
    Integrable (fun ω => dot xs (X ω) (X ω)) μ ∧
    (∫ ω, dot xs (X ω) (X ω) ∂μ) = (xs.length : ℝ) := by
  induction xs with
  | nil => simp [dot,total]
  | cons i l ih =>
    obtain ⟨hi,one⟩ := normal_sq (coord i)
    refine ⟨hi.add ih.1,?_⟩
    change (∫ ω, X ω i * X ω i + dot l (X ω) (X ω) ∂μ) = _
    rw [integral_add hi ih.1, one, ih.2]
    simp [add_comm]

variable [DecidableEq V]

/-- Independence is needed across coordinates, not across the events in
    projection_miss. The projection law follows by finite convolution. -/
theorem gaussian_projection {X : Ω → V → ℝ} (vs : List V) (nd : vs.Nodup)
    (indep : iIndepFun (fun i ω => X ω i) μ)
    (coord : ∀ i, μ.map (fun ω => X ω i) = gaussianReal 0 1)
    (v : V → ℝ) (unit : dot vs v v = 1) :
    μ.map (fun ω => dot vs (X ω) v) = gaussianReal 0 1 := by
  let Y := fun i ω => X ω i * v i
  have scaled (i : V) : μ.map (Y i) = gaussianReal 0 ⟨(v i)^2,sq_nonneg _⟩ := by
    have hm : AEMeasurable (fun ω => X ω i) μ := by
      exact gaussian_measurable (coord i)
    change μ.map ((· * v i) ∘ (fun ω => X ω i)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id'.mul_const _).aemeasurable hm,
      coord, gaussianReal_map_mul_const, mul_zero, mul_one]
    rfl
  have meas (i : V) : AEMeasurable (Y i) μ := by
    exact (gaussian_measurable (coord i)).mul_const _
  have ind : iIndepFun Y μ :=
    indep.comp (fun i x => x * v i) (fun _ => measurable_id'.mul_const _)
  have h (xs : List V) (nd' : xs.Nodup) :
      μ.map (fun ω => dot xs (X ω) v) = gaussianReal 0 ⟨dot xs v v, square_nonneg xs v⟩ := by
    induction xs with
    | nil =>
      change μ.map (fun _ => (0:ℝ)) = gaussianReal 0 0
      rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
    | cons i xs ih =>
      obtain ⟨fresh,ndl⟩ := List.nodup_cons.mp nd'
      have ind' := ind.indepFun_finsetSum_of_notMem₀ meas
        (show i ∉ xs.toFinset by simpa using fresh)
      rw [←show (fun ω => dot xs (X ω) v) = ∑ j ∈ xs.toFinset, Y j from
        total_fun_toFinset xs ndl Y] at ind'
      have tail : AEMeasurable (fun ω => dot xs (X ω) v) μ := by
        rw [show (fun ω => dot xs (X ω) v) = ∑ j ∈ xs.toFinset, Y j from
          total_fun_toFinset xs ndl Y]
        exact Finset.aemeasurable_sum _ (fun j _ => meas j)
      have add := gaussianReal_add_gaussianReal_of_indepFun ind'.symm
        ⟨meas i, scaled i⟩ ⟨tail, ih ndl⟩
      rw [add_zero] at add
      have varEq : (⟨(v i)^2,sq_nonneg _⟩ : NNReal) + ⟨dot xs v v, square_nonneg xs v⟩ =
          ⟨dot (i::xs) v v, square_nonneg (i::xs) v⟩ := by
        rw [←NNReal.coe_inj, NNReal.coe_add]
        change (v i)^2 + dot xs v v = v i * v i + dot xs v v
        ring
      rw [varEq] at add
      exact add
  have varOne : (⟨dot vs v v,square_nonneg vs v⟩ : NNReal) = 1 := by
    rw [←NNReal.coe_inj]
    exact unit
  rw [h vs nd, varOne]

/-- One spectral call, for a fixed valid walk with no gap. The starts are
    centered i.i.d. N(0,1) coordinates. The bounds are simultaneous for
    arbitrary trajectories satisfying the residual constraints, so the
    solver's errors may depend on the draw and on all earlier iterates.

    Measure.real bounds the outer probability, without requiring measurable
    solver internals or measurable tie-breaking in the sweep. -/
theorem gaussian_sweep {lam load : E → ℝ} {x : Walk V E ℝ}
    (G : Graph vs es src dst) (hn : 2 ≤ vs.length)
    (valid : Valid vs es src dst (ell vs) lam load x)
    (fail : ¬ Slow.Gap vs (applyP vs x.P))
    (X : Ω → V → ℝ)
    (indep : iIndepFun (fun i ω => X ω i) μ)
    (coord : ∀ i, μ.map (fun ω => X ω i) = gaussianReal 0 1)
    (g r : Ω → ℕ → V → ℝ) (mean : Ω → ℝ) (m : Ω → ℕ → ℝ)
    (a B τ : ℝ) (J : ℕ)
    (tol : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 < B)
    (margin : 2^J * B + 4^J * (4*τ) ≤ 3^J * a)
    (init : ∀ ω, g ω 0 = fun j => X ω j - mean ω)
    (center : ∀ ω i, i ≤ J → total vs (g ω i) = 0)
    (raw : ∀ ω i, i < J → ∀ u, system vs es src dst x.w (fun j => g ω (i+1) j + m ω i) u =
      g ω i u + r ω i u)
    (residual : ∀ ω i, i < J → dot vs (r ω i) (r ω i) ≤ τ*τ) :
    μ.real {ω | ¬ ∃ (i : ℕ) (u : ℝ) (b : Bool) (s : ℝ),
        let t := fun j => g ω (i+1) j - u
        i < J ∧ 0 < dot vs (g ω (i+1)) (g ω (i+1)) ∧
        form es src dst x.w (g ω (i+1)) (g ω (i+1)) ≤ dot vs (g ω (i+1)) (g ω (i+1)) ∧
        Sweep.Median vs t ∧ 0 ≤ s ∧ s ∈ (0 :: vs.map (fun j => Sweep.part b (t j))) ∧
        Sweep.Good vs es src dst x.c (factor vs) (Sweep.side b t s)} ≤
      a + (vs.length : ℝ) / B^2 := by
  obtain ⟨v,d,centered,unit,h₁,h₂,eig⟩ := slow_eigenvector G valid.equation fail
  have law := gaussian_projection vs G.ndV indep coord v unit
  obtain ⟨finite,expect⟩ := gaussian_norm vs coord
  have miss := projection_miss law (fun ω => square_nonneg vs (X ω)) finite
    expect.le ha hb margin
  refine (measureReal_mono ?_).trans miss
  intro ω bad
  change 3^J * |dot vs (X ω) v| ≤ 2^J * Real.sqrt (dot vs (X ω) (X ω)) + 4^J * (4*τ)
  apply le_of_not_gt
  intro sep
  apply bad
  have proj : dot vs (g ω 0) v = dot vs (X ω) v := by
    rw [init, projection_shift vs _ _ _ centered]
  have hq : dot vs (g ω 0) (g ω 0) ≤ dot vs (X ω) (X ω) := by
    have lower := Ground.centered_norm vs (g ω 0) (-mean ω) (center ω 0 (by omega))
    have plus (i : V) : g ω 0 i - -mean ω = X ω i := by
      rw [init]
      ring
    simp only [plus] at lower
    exact lower
  let n := fun i => Real.sqrt (dot vs (g ω i) (g ω i))
  have norm (i : ℕ) (_ : i ≤ J) : 0 ≤ n i ∧ dot vs (g ω i) (g ω i) = n i * n i :=
    ⟨Real.sqrt_nonneg _, (Real.mul_self_sqrt (square_nonneg vs (g ω i))).symm⟩
  rcases Spectral.test vs es src dst x.w G.ndV G.allV (g ω) (r ω) (m ω) n τ J tol norm
    (center ω) (raw ω) (residual ω) with ok | missed
  · obtain ⟨i,hi,cg,pos,low⟩ := ok
    obtain ⟨u,med⟩ := Sweep.median vs (g ω (i+1))
    have par := (bounds vs hn).1
    obtain ⟨b,s,hs,good⟩ := Slow.cheap_at vs es src dst x.c x.w lam x.h (g ω (i+1))
      x.alpha x.beta (factor vs) (ell vs) u G.allV (fun e => (valid.capPos e).le)
      valid.incidence valid.ratePos valid.occupation valid.rate valid.dominates
      par.apos par.ellpos.le par.factor cg pos med low
    obtain ⟨s',mem,hs',eq⟩ := Sweep.finite_grid vs (fun j => g ω (i+1) j - u) G.allV b s hs
    rw [←eq] at good
    exact ⟨i,u,b,s',hi,pos,low,med,hs',mem,good⟩
  · have eq (z : ℝ) : mag z = |z| := by
      unfold mag
      split
      next h => exact (abs_of_nonpos h).symm
      next h => exact (abs_of_pos (not_le.mp h)).symm
    have br := missed v d unit h₁ h₂ eig
    rw [eq,proj] at br
    have good := lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq)
      (by positivity : 0 ≤ (2:ℝ)^J)) (le_refl (4^J * (4*τ)))) sep
    exact False.elim ((not_lt_of_ge br) good)

/-- Concrete parameters for an outer failure bound of 2a. The condition on
    J is geometric, so inverse polynomial a permits logarithmically many steps
    and an inverse polynomial tolerance. -/
theorem gaussian_parameters (N a : ℝ) (J : ℕ) (hN : 0 < N) (ha : 0 < a)
    (steps : 2 * Real.sqrt (N/a) ≤ (3/2:ℝ)^J * a) :
    let B := Real.sqrt (N/a)
    let τ := (3:ℝ)^J * a / (8 * 4^J)
    0 < B ∧ 0 < τ ∧ 2^J * B + 4^J * (4*τ) ≤ 3^J * a ∧ a + N / B^2 = 2*a := by
  dsimp only
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div] at steps
    have h := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^J)).mp steps
    have cancel : (4:ℝ)^J * (4 * ((3:ℝ)^J * a / (8 * 4^J))) = (3:ℝ)^J * a/2 := by
      field_simp
      norm_num
    rw [cancel]
    linarith
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring

end UniformCut.RealCut
