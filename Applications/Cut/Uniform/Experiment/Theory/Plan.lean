/- A whole draw is scored against a walk selected before that draw. -/
import Applications.Cut.Uniform.Experiment.Theory.Observed
import Applications.Cut.Uniform.Analysis.Theory.Gaussian
import Applications.Cut.Uniform.Analysis.Theory.Cauchy.Basic
import Applications.Cut.Uniform.Experiment.Theory.Fresh

noncomputable section
namespace UniformCut.Observed
open RealCut MeasureTheory ProbabilityTheory Sides CutCertificate Spectral
variable {V E T I D J : Type} [DecidableEq V]
  {vs : List V} {es : List E} {src dst : E → V} {G : Graph vs es src dst}

/-- Data fixed before the current call's random probes are seen. -/
structure Plan (G : Graph vs es src dst) where
  x : Walk V E ℝ
  lam : E → ℝ
  load : E → ℝ
  valid : Valid vs es src dst (ell vs) lam load x

/-- A draw d supplies a vector for the power test and a batch of probes.
    Unused probes may be sampled in advance and ignored. -/
structure Experiment (D V : Type) where
  start : D → V → ℝ
  probes : ℕ → D → V → ℝ
  js : List ℕ
  steps : ℕ
  τ : ℝ

variable {p : Experiment D V}

def Signal (s : Plan G) (p : Experiment D V) (d : D) : Prop :=
  ∀ fail : ¬ Slow.Gap vs (Voltages.applyP vs s.x.P),
    let a := Classical.choose (slow_eigenvector G s.valid.equation fail)
    2^p.steps * Real.sqrt (dot vs (p.start d) (p.start d)) + 4^p.steps * (4*p.τ) <
      3^p.steps * |dot vs (p.start d) a|

def GoodDraw (s : Plan G) (p : Experiment D V) (d : D) : Prop :=
  Signal s p d ∧ ∀ e, Sketch.Tails p.js (s.load e) (fun j =>
    Sketch.sample src dst s.x.w s.x.c (Voltages.applyP vs s.x.P (p.probes j d)) e)

theorem centered_signal (s : Plan G) (d : D) (sig : Signal s p d)
    (m : Miss vs es src dst s.x) (b : ℝ) (init : m.g 0 = fun i => p.start d i - b)
    (steps : m.steps = p.steps) (tol : m.τ ≤ p.τ) :
    visible G s.valid m := by
  intro fail
  let a := Classical.choose (slow_eigenvector G s.valid.equation fail)
  obtain ⟨_,center,_⟩ := Classical.choose_spec (slow_eigenvector G s.valid.equation fail)
  have proj : dot vs (m.g 0) a = dot vs (p.start d) a := by
    rw [init, projection_shift vs _ _ _ center]
  have bd : dot vs (m.g 0) (m.g 0) ≤ dot vs (p.start d) (p.start d) := by
    have h := Ground.centered_norm vs (m.g 0) (-b) (m.centered 0 (Nat.zero_le _))
    have eq (i : V) : m.g 0 i - -b = p.start d i := by rw [init]; ring
    simp only [eq] at h
    exact h
  dsimp only
  rw [steps, proj]
  apply lt_of_le_of_lt _ (sig fail)
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt bd) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tol (by norm_num)) (by positivity))

section Probability
variable [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]

/-- Distributional inputs for one draw. The two kinds of probes need
    no independence from one another. -/
structure Sampling (p : Experiment D V) (ν : Measure D) : Prop where
  normal : ∀ i, ν.map (fun d => p.start d i) = gaussianReal 0 1
  coordinates : iIndepFun (fun i d => p.start d i) ν
  nd : p.js.Nodup
  meas : ∀ j, Measurable (p.probes j)
  fresh : iIndepFun p.probes ν
  independent : ∀ j, iIndepFun (fun i d => p.probes j d i) ν
  scalar : ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ StandardCauchy ρ ∧
    ∀ j i, ν.map (fun d => p.probes j d i) = ρ

theorem one_call [Fintype E] (s : Plan G) (draw : Sampling p ν) {a B : ℝ}
    (ha : 0 ≤ a) (hb : 0 < B)
    (margin : 2^p.steps * B + 4^p.steps * (4*p.τ) ≤ 3^p.steps * a) :
    ν.real {d | ¬GoodDraw s p d} ≤ a + (vs.length:ℝ) / B^2 +
      2 * (Fintype.card E:ℝ) * Real.exp (-(p.js.length:ℝ)/18) := by
  have power : ν.real {d | ¬ Signal s p d} ≤ a + (vs.length:ℝ) / B^2 := by
    by_cases gap : Slow.Gap vs (Voltages.applyP vs s.x.P)
    · have emp : {d | ¬ Signal s p d} = ∅ := by
        ext d
        simp [Signal,gap]
      rw [emp, measureReal_empty]
      positivity
    · let v := Classical.choose (slow_eigenvector G s.valid.equation gap)
      obtain ⟨_,_,unit,_⟩ := Classical.choose_spec (slow_eigenvector G s.valid.equation gap)
      have law := gaussian_projection vs G.ndV draw.coordinates draw.normal v unit
      obtain ⟨finite,expect⟩ := gaussian_norm vs draw.normal
      have prob := projection_miss law (fun d => square_nonneg vs (p.start d)) finite
        expect.le ha hb margin
      refine le_trans (measureReal_mono ?_) prob
      intro d bad
      change 3^p.steps * |dot vs (p.start d) v| ≤ 2^p.steps * Real.sqrt (dot vs (p.start d) (p.start d)) + 4^p.steps * (4*p.τ)
      apply le_of_not_gt
      intro ok
      exact bad (fun _ => ok)
  obtain ⟨ρ,inst,h,coord⟩ := draw.scalar
  have sketch := cauchy_sketch G s.valid h p.js draw.nd p.probes draw.meas draw.fresh
    draw.independent coord
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add power sketch))
  intro d bad
  by_cases sig : Signal s p d
  · exact Or.inr (Classical.not_forall.mp (fun h => bad ⟨sig,h⟩))
  · exact Or.inl sig
end Probability

/-- An intrinsic failure event, independent of the auxiliary eigenvector
    selected in Signal. Failure means that some admissible power solve
    misses a genuinely slow walk, or some edge lacks a required majority. -/
def Unsafe (s : Plan G) (p : Experiment D V) (d : D) : Prop :=
  ((¬ Slow.Gap vs (Voltages.applyP vs s.x.P)) ∧
    ∃ (m : Miss vs es src dst s.x) (b : ℝ), m.g 0 = (fun i => p.start d i - b) ∧
      m.steps = p.steps ∧ m.τ ≤ p.τ) ∨
  ∃ e, ¬ Sketch.Tails p.js (s.load e) (fun j =>
    Sketch.sample src dst s.x.w s.x.c (Voltages.applyP vs s.x.P (p.probes j d)) e)

theorem unsafe_bad (s : Plan G) (p : Experiment D V) (d : D)
    (h : Unsafe s p d) : ¬ GoodDraw s p d := by
  intro good
  rcases h with ⟨slow,m,b,init,steps,tol⟩ | ⟨e,bad⟩
  · exact slow (gap G s.valid m (centered_signal s d good.1 m b init steps tol))
  · exact bad (good.2 e)

/-- Replay uses the probes themselves. No successful statistical event,
    spectral gap or estimate quality is required of the recorded steps. -/
inductive Replay (G : Graph vs es src dst) (js : List J) (q : J → E → ℝ)
    (u base : E → ℝ) (K : ℝ) (p : Experiment D V) (tape : ℕ → Plan G × D) :
    (J → ℝ) → List T → Side ℝ vs → ℕ → Option (Side ℝ vs) → Prop where
  | done (w X k) : Replay G js q u base K p tape w [] X k (some X)
  | timeout (w a ts X) : Replay G js q u base K p tape w (a :: ts) X 0 none
  | sweep {w a ts X h lam load x Y k out} :
    Persistent.Call vs es src dst js q u base (factor vs) (ell vs) w X h lam load x →
    Persistent.SweepStep vs es src dst x (factor vs) Y →
    Replay G js q u base K p tape w (a :: ts) Y k out →
    Replay G js q u base K p tape w (a :: ts) X (k+1) out
  | update {w a ts X h} {r : E → ℝ} {k out}
    (call : Persistent.Call vs es src dst js q u base (factor vs) (ell vs) w X h
      (tape k).1.lam (tape k).1.load (tape k).1.x)
    (m : Miss vs es src dst (tape k).1.x) (b : Batch vs es src dst (tape k).1.x r)
    (shift : ℝ) :
    m.g 0 = (fun i => p.start (tape k).2 i - shift) →
    m.steps = p.steps → m.τ ≤ p.τ → b.probes = p.js →
    b.g = (fun j => p.probes j (tape k).2) →
    Replay G js q u base K p tape
      (Weights.step K w (Pricing.score es q (fun e => Pricing.sketch (r e)))) ts X k out →
    Replay G js q u base K p tape w (a :: ts) X (k+1) out

theorem replay {js : List J} {q : J → E → ℝ} {u base : E → ℝ} {K : ℝ}
    {tape : ℕ → Plan G × D} {w : J → ℝ} {ts : List T} {X : Side ℝ vs}
    {N : ℕ} {out : Option (Side ℝ vs)}
    (run : Replay G js q u base K p tape w ts X N out) :
    Trace G js q u base K (fun i => ¬ Unsafe (tape i).1 p (tape i).2) w ts X N out := by
  induction run with
  | done => exact .done _ _ _
  | timeout => exact .timeout _ _ _ _
  | sweep call cut _ ih => exact .sweep call cut ih
  | @update w a ts X h r k o call m b sh init st tol list probes _ ih =>
    refine .update call m b ?_ ih
    intro safe
    constructor
    · intro fail
      exact False.elim (safe (.inl ⟨fail,m,sh,init,st,tol⟩))
    · unfold tails
      rw [list, probes]
      exact fun e => Classical.byContradiction (fun bad => safe (.inr ⟨e,bad⟩))

end UniformCut.Observed
