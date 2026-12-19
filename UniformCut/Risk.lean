/-
Probability accounting for the checked numerical trace. Calls count down.
A local error estimate is needed only up to the first failure.
-/
import UniformCut.Observed
import Mathlib.MeasureTheory.Measure.Real

noncomputable section
namespace UniformCut.Observed
open MeasureTheory CutCertificate Sides RealCut
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- A common probability bound for a finite sequence of possibly dependent events. -/
theorem union_le (N : ℕ) (events : ℕ → Set Ω) (δ : ℝ)
    (each : ∀ i ∈ Finset.range N, μ.real (events i) ≤ δ) :
    μ.real (⋃ i ∈ Finset.range N, events i) ≤ N * δ := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, μ.real (events i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, δ := Finset.sum_le_sum each
    _ = N * δ := by simp

def survived (N : ℕ) (ok : ℕ → Ω → Prop) (i : ℕ) : Set Ω :=
  {ω | ∀ j, i < j → j < N → ok j ω}

/-- The good prefix is the intersection of all good events at larger
    indices. The per-call hypothesis is in multiplication form, so no
    conditional probability at a null prefix is required. -/
def Risk (μ : Measure Ω) (N : ℕ) (ok : ℕ → Ω → Prop) (δ : ℝ) : Prop :=
  ∀ i, i < N → μ.real {ω | ω ∈ survived N ok i ∧ ¬ok i ω} ≤
    δ * μ.real (survived N ok i)

theorem first_failure {N : ℕ} {ok : ℕ → Ω → Prop} {δ : ℝ} (nn : 0 ≤ δ)
    (risk : Risk μ N ok δ) (bad : Set Ω)
    (safe : ∀ ω, (∀ i, i < N → ok i ω) → ω ∉ bad) :
    μ.real bad ≤ N * δ := by
  classical
  let first := fun i => {ω | ω ∈ survived N ok i ∧ ¬ok i ω}
  have subset : bad ⊆ ⋃ i ∈ Finset.range N, first i := by
    intro ω failed
    have h : ¬ ∀ j, j < N → ok j ω := fun all => safe ω all failed
    push_neg at h
    obtain ⟨j,hj,hf⟩ := h
    let S := (Finset.range N).filter (fun k => ¬ok k ω)
    have ne : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hf⟩⟩
    let i := S.max' ne
    have hi := Finset.mem_filter.mp (S.max'_mem ne)
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi.1,?_,hi.2⟩⟩
    intro k hk lt
    by_contra notOk
    exact (not_le_of_gt hk) (Finset.le_max' S k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,notOk⟩))
  have small (i) (hi : i ∈ Finset.range N) : μ.real (first i) ≤ δ := by
    have p : μ.real (survived N ok i) ≤ 1 := by
      simpa using (measureReal_mono (μ := μ) (Set.subset_univ (survived N ok i)))
    exact (risk i (Finset.mem_range.mp hi)).trans ((mul_le_mul_of_nonneg_left p nn).trans_eq
      (mul_one _))
  exact (measureReal_mono subset (measure_ne_top _ _)).trans
    (union_le N first δ small)

variable {V E I : Type} [DecidableEq V] [DecidableEq E]
variable {vs : List V} {es : List E} {src dst : E → V} {u : E → ℝ}

/-- A bound on the probability of a timeout or an inaccurate cut.
    The hypotheses allow the next walk to depend on all earlier outcomes.
    They explicitly require the trace and the first-failure risk bounds. -/
theorem returned_cut (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    {t : ℝ} {F : Side ℝ vs} (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ)
    (ne : is ≠ []) (allI : ∀ i, i ∈ is) (hK : 1 ≤ K)
    (cov : ∀ S : Side ℝ vs, Covers vs (Start.cut vs es (Clipping.clip vs es t u) src dst S)
      (fun i => Start.cut vs es (Clipping.clip vs es t u) src dst (test i)) K) :
    ∃ i, (∀ j, value vs es (Clipping.clip vs es t u) src dst (test i) ≤
        value vs es (Clipping.clip vs es t u) src dst (test j)) ∧
      ∀ (ok : ℕ → Ω → Prop) (out : Ω → Option (Side ℝ vs)) (δ : ℝ),
        0 ≤ δ → Risk μ (limit es is K) ok δ →
        (∀ ω, Execution G (Clipping.clip vs es t u) is test K i (fun a => ok a ω) (out ω)) →
        μ.real {ω | ¬ Success vs es src dst u F (out ω)} ≤ limit es is K * δ := by
  obtain ⟨i,best,safe⟩ := safe_run G n conn hu cert is test K ne allI hK cov
  refine ⟨i,best,?_⟩
  intro ok out δ nn risk run
  exact first_failure nn risk _ (fun ω all failed => failed (safe _ _ (run ω) all))

end UniformCut.Observed
