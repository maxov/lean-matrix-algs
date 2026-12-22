module
public import Algorithms.Machine.Randomness.Online.Accounting
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Almost-sure termination, exact output laws and deterministic cutoffs
from bounds uniform over the instruction clock. -/
@[expose] public section
namespace RAMLib.Online
open Cslib Filter Topology
noncomputable section
variable {σ α : Type} {s : Source} {step : σ → Action s σ α} {x : σ} {T : ℝ}

def unfinished (a : Trace α) : ℝ := if a.result.isNone then 1 else 0

def observed (f : α → ℝ) (a : Trace α) : ℝ := a.result.elim 0 f

def resolve (fallback : α) (a : Trace α) := a.result.getD fallback

def AverageTime (step : σ → Action s σ α) (x : σ) (T : ℝ) :=
  ∀ t, (run step t x).expectReal (fun a => (a.time:ℝ)) ≤ T

def AlmostSure (step : σ → Action s σ α) (x : σ) :=
  Tendsto (fun t => (run step t x).expectReal unfinished) atTop (𝓝 0)

namespace AverageTime

theorem tail (h : AverageTime step x T) (t : ℕ) :
    t * (run step t x).expectReal unfinished ≤ T := by
  rw [← ProbComp.expectReal_mul_left]
  refine (ProbComp.expectReal_mono_on_support ?_).trans (h t)
  intro a ha
  have paid := (within step t x a ha).2.2
  cases e : a.result with
  | none => simp [unfinished,e,paid e]
  | some => simp [unfinished,e]

theorem terminates (h : AverageTime step x T) : AlmostSure step x := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop T) (Eventually.of_forall ?_) ?_
  · intro t
    exact (ProbComp.expectReal_const _ 0).ge.trans (ProbComp.expectReal_mono_on_support
      (fun a _ => by unfold unfinished; split <;> simp))
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (le_div_iff₀ (by exact_mod_cast ht : (0:ℝ) < t)).mpr (by
    rw [mul_comm]; exact h.tail t)

/-- Two one-sided bounds on completed paths identify the law, including
for a non-dyadic target. The bounded variant may substitute any fallback. -/
theorem exact_law (h : AverageTime step x T) (f : α → ℝ) (p : ℝ)
    (upper : ∀ t, (run step t x).expectReal (observed f) ≤ p)
    (lower : ∀ t, (run step t x).expectReal (observed fun a => 1-f a) ≤ 1-p) :
    Tendsto (fun t => (run step t x).expectReal (observed f)) atTop (𝓝 p) := by
  have low : Tendsto (fun t => p - (run step t x).expectReal unfinished) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).sub h.terminates
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds ?_ upper
  intro t
  have eq : observed (fun a => 1-f a) = fun a => 1 - unfinished a - observed f a := by
    funext a
    cases e : a.result <;> simp [e,unfinished,observed]
  have le := lower t
  rw [eq,ProbComp.expectReal_sub,ProbComp.expectReal_sub,ProbComp.expectReal_const] at le
  linarith

theorem truncation (h : AverageTime step x T) (f : α → ℝ)
    (hi : ∀ a, f a ≤ 1) (fallback : α) (t : ℕ) (ht : 0 < t) :
    (resolve fallback <$> run step t x).expectReal f ≤
      (run step t x).expectReal (observed f) + T / t := by
  rw [ProbComp.expectReal_map]
  refine le_trans (b := (run step t x).expectReal (fun a => observed f a + unfinished a))
    (ProbComp.expectReal_mono_on_support ?_) ?_
  · intro a _
    cases e : a.result <;> simp [e,observed,resolve,unfinished,hi]
  rw [ProbComp.expectReal_add]
  exact add_le_add le_rfl ((le_div_iff₀ (by exact_mod_cast ht : (0:ℝ) < t)).mpr
    (by rw [mul_comm]; exact h.tail _))

end AverageTime
end
end RAMLib.Online
