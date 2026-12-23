/-
The main probabilistic statement, with all algorithmic and sampling
hypotheses exposed. See UniformCut.Analysis.Final for the deterministic reference version.
-/
import Applications.Cut.Uniform.Experiment.Theory.Plan

noncomputable section
namespace UniformCut.Observed
open RealCut MeasureTheory Sides CutCertificate

variable {V E I S D Ω : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
  {vs : List V} {es : List E} {src dst : E → V} {G : Graph vs es src dst}
  {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

def failureBudget (n m : ℕ) (p : Experiment D V) (a B : ℝ) : ℝ :=
  a + (n:ℝ) / B^2 + 2 * (m:ℝ) * Real.exp (-(p.js.length:ℝ)/18)

omit [DecidableEq V] in
/-- N calls cost at most N times the one-call budget. Allocating a third
    of a per-call budget to each term gives the requested overall risk. -/
theorem parameters (n m N : ℕ) (p : Experiment D V) (a : ℝ)
    (hn : 0 < n) (ha : 0 < a)
    (steps : 2 * Real.sqrt ((n:ℝ)/a) ≤ (3/2:ℝ)^p.steps * a)
    (tol : p.τ ≤ (3:ℝ)^p.steps * a / (8 * 4^p.steps))
    (probes : 18 * Real.log (2 * (m:ℝ) / a) ≤ (p.js.length:ℝ)) :
    let B := Real.sqrt ((n:ℝ)/a)
    0 < B ∧ 2^p.steps * B + 4^p.steps * (4*p.τ) ≤ 3^p.steps * a ∧
      (N:ℝ) * failureBudget n m p a B ≤ N * (3*a) := by
  obtain ⟨hb,_,margin,eq⟩ := gaussian_parameters n a p.steps (by positivity) ha steps
  refine ⟨hb,le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tol (by norm_num))
      (by positivity))) margin,?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold failureBudget
  rw [eq]
  linarith [Concentration.budget m p.js.length a ha probes]

/-- Raw records of draws and solves. The state and the fresh random vector
    are paired before the step. Indices count down from the call limit. -/
def Program (G : Graph vs es src dst) (u : E → ℝ) (is : List I)
    (test : I → Side ℝ vs) (K : ℝ) (i : I) (p : Experiment D V)
    (state : S → Plan G) (Y : ℕ → S × D) (out : Option (Side ℝ vs)) : Prop :=
  Replay G (tests es is) (Persistent.tests vs es src dst u test) u (uniform es) K p
    (fun k => (state (Y k).1, (Y k).2)) (fun _ => 1)
    (List.finRange (rounds (tests es is) K)) (test i) (limit es is K) out

variable [MeasurableSpace S] [MeasurableSpace D] [MeasurableSpace Ω]
  {ν : Measure D} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The starting index is fixed before sampling. A timeout counts as an
    error. The state may change adaptively and its law may vary by call.
    At each call its joint law with the fresh randomness must be a product.
    Measurability is required only of the intrinsic bad event on state × draw.
    Neither a successful power test nor accurate edge medians are hypotheses. -/
theorem sampled (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ Z : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst Z)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K)
    (p : Experiment D V) (draw : Sampling p ν) (a B : ℝ) (ha : 0 ≤ a) (hb : 0 < B)
    (margin : 2^p.steps * B + 4^p.steps * (4*p.τ) ≤ 3^p.steps * a) :
    ∃ i, (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
        value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
      ∀ (state : S → Plan G) (Y : ℕ → Ω → S × D) (out : Ω → Option (Side ℝ vs)),
        MeasurableSet {z : S × D | Unsafe (state z.1) p z.2} →
        (∀ k, k < limit es is K → ∃ ρ : Measure S, IsProbabilityMeasure ρ ∧
          ProbabilityTheory.HasLaw (Y k) (ρ.prod ν) μ) →
        (∀ ω, Program G (Clipping.clip vs es t u) is test K i p state
          (fun k => Y k ω) (out ω)) →
        μ.real {ω | ¬ Success vs es src dst u F (out ω)} ≤
          limit es is K * failureBudget vs.length (Fintype.card E) p a B := by
  obtain ⟨i,best,safe⟩ := safe_run G n conn hu cert is test K ne allI hK cov
  refine ⟨i,best,?_⟩
  intro state Y out meas fresh run
  let δ := failureBudget vs.length (Fintype.card E) p a B
  have nn : 0 ≤ δ := by unfold δ failureBudget; positivity
  let bad := {z : S × D | Unsafe (state z.1) p z.2}
  have each (k) (hk : k < limit es is K) : μ.real {ω | Y k ω ∈ bad} ≤ δ := by
    obtain ⟨ρ,inst,law⟩ := fresh k hk
    refine fresh_bound (Y k) law bad meas δ nn ?_
    intro s
    refine le_trans (measureReal_mono ?_) (one_call (state s) draw ha hb margin)
    exact fun d h => unsafe_bad (state s) p d h
  refine union_bound (limit es is K) (fun k => {ω | Y k ω ∈ bad}) δ each _ ?_
  intro ω good failed
  exact failed (safe _ _ (replay (run ω)) good)

end UniformCut.Observed
