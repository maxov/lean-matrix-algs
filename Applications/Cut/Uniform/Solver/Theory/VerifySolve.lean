/-
  A sparse residual test can certify an answer even when the solver's
  own accuracy event failed. Markov and a union bound control a single
  capped trial under any finite measure, including a history restriction.
-/
import Applications.Cut.Uniform.Solver.Theory.SDD
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace UniformCut.SDD
open MeasureTheory Spectral

variable {Ω V E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {F : ℝ}

/-- No independence is needed between the work and the observed residual. -/
theorem capped_trial (work : Ω → ℝ) (passes : Ω → Prop)
    (pos : 0 < F) (nn : ∀ ω, 0 ≤ work ω) (finite : Integrable work μ)
    (mean : (∫ ω, work ω ∂μ) ≤ F * μ.real Set.univ)
    (bad : μ.real {ω | ¬ passes ω} ≤ μ.real Set.univ / 4) :
    μ.real {ω | 4*F < work ω ∨ ¬ passes ω} ≤ μ.real Set.univ / 2 := by
  have late : μ.real {ω | 4*F ≤ work ω} ≤ μ.real Set.univ / 4 := by
    have markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nn) finite (4*F)
    apply le_of_mul_le_mul_left _ (show 0 < 4 * F by positivity)
    exact (markov.trans mean).trans_eq (by ring)
  have sub : {ω | 4*F < work ω ∨ ¬ passes ω} ⊆
      {ω | 4*F ≤ work ω} ∪ {ω | ¬passes ω} := fun _ h => Or.imp le_of_lt id h
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add late bad).trans_eq (by ring)))

variable [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
  {w : E → ℝ} {d rhs x y : V → ℝ} {L D W B τ ε : ℝ}

/-- Evaluated on the raw output, before any recentering. -/
def Passes (vs : List V) (es : List E) (src dst : E → V)
    (d : V → ℝ) (w : E → ℝ) (rhs y : V → ℝ) (τ : ℝ) : Prop :=
  let r := fun i => applyM vs es src dst d w y i - rhs i
  dot vs r r ≤ τ*τ

theorem passes_of_approx (G : Graph vs es src dst) (b : Bounds d w L D W)
    (size : dot vs rhs rhs ≤ B^2) (nn : 0 ≤ B) (pos : 0 ≤ τ)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es L D W B τ)
    (solver : Approx vs es src dst d w rhs y ε) :
    Passes vs es src dst d w rhs y τ :=
  absolute G b solver size (precision b es nn pos lo hi)

/-- A passing candidate has small solution error and small residual in every
    coordinate. This uses only the check, even on an unlucky solver draw. -/
theorem checked (G : Graph vs es src dst) (b : Bounds d w 1 D W)
    (sol : applyM vs es src dst d w x = rhs) (tol : 0 ≤ τ)
    (ok : Passes vs es src dst d w rhs y τ) :
    let error := fun i => y i - x i
    let r := fun i => applyM vs es src dst d w y i - rhs i
    dot vs error error ≤ τ*τ ∧
      (∀ i, -τ ≤ error i ∧ error i ≤ τ) ∧ ∀ i, -τ ≤ r i ∧ r i ≤ τ := by
  have bound := (norm_bounds G b (fun i => y i - x i)).1
  rw [difference, sol, one_pow, one_mul] at bound
  have err := bound.trans ok
  exact ⟨err,Sketch.coordinate vs _ τ tol G.allV err,Sketch.coordinate vs _ τ tol G.allV ok⟩

/-- An accuracy failure can only enlarge the set of rejected trials. The
    two 1/4 bounds may come from the same random bits. The statement applies
    unchanged to a finite measure restricted to an earlier history. -/
theorem capped_solver (G : Graph vs es src dst) (b : Bounds d w L D W)
    (size : dot vs rhs rhs ≤ B^2) (nn : 0 ≤ B) (tol : 0 ≤ τ)
    (lo : 0 ≤ ε) (hi : ε ≤ tolerance es L D W B τ)
    (work : Ω → ℝ) (answer : Ω → V → ℝ) (pos : 0 < F)
    (wn : ∀ ω, 0 ≤ work ω) (finite : Integrable work μ)
    (mean : (∫ ω, work ω ∂μ) ≤ F * μ.real Set.univ)
    (bad : μ.real {ω | ¬ Approx vs es src dst d w rhs (answer ω) ε} ≤ μ.real Set.univ / 4) :
    μ.real {ω | 4*F < work ω ∨ ¬ Passes vs es src dst d w rhs (answer ω) τ} ≤
      μ.real Set.univ / 2 := by
  refine capped_trial work _ pos wn finite mean (le_trans (measureReal_mono ?_) bad)
  intro ω fail accurate
  exact fail (passes_of_approx G b size nn tol lo hi accurate)

end UniformCut.SDD
