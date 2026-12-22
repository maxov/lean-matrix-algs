module
public import Algorithms.Machine.Randomness.Online.Run
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-! Accounting for the actual query tree. The word count is the number of
completed source calls. The meter also inspects the individual queries
inside each call. -/
@[expose] public section
namespace RAMLib.Online
open Cslib
noncomputable section
variable {σ α : Type} {s : Source} (step : σ → Action s σ α)

theorem within (t : ℕ) (x : σ) :
    ∀ a ∈ (run step t x).support, a.time ≤ t ∧ a.draws*(s.cost+1) ≤ a.time ∧
      (a.result = none → a.time = t) := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    intro a ha
    cases t with
    | zero => rw [run] at ha; supp_cases ha; simp [timeout]
    | succ t =>
      rw [run] at ha
      cases e : step x <;> simp only [e] at ha
      case next y =>
        supp_cases ha with ⟨b,hb,rfl⟩
        obtain ⟨le,bound,full⟩ := ih t (by omega) y b hb
        simp only [Trace.charge,zero_add]
        exact ⟨by omega,by omega, fun h => by have := full h; omega⟩
      case draw k =>
        split at ha
        · supp_cases ha with ⟨j,_,b,hb,rfl⟩
          obtain ⟨le,bound,full⟩ := ih _ (by omega) (k j) b hb
          simp only [Trace.charge,add_mul,one_mul]
          exact ⟨by omega,by omega, fun h => by have := full h; omega⟩
        supp_cases ha
        simp [timeout]
      all_goals supp_cases ha; simp [timeout]

theorem record_map {γ : Type} (m : ProbComp α) (f : α → γ) (j : ℕ) :
    Meter.record (f <$> m) j = (fun a => (f a.1,a.2)) <$> Meter.record m j := by
  induction m generalizing j with
  | pure => rfl
  | liftBind q k ih =>
    apply congrArg (PFunctor.FreeM.liftBind q)
    exact funext fun a => ih a (j+1)

theorem metered (t : ℕ) (x : σ) (i : ℕ) :
    ∀ z ∈ (Meter.record (run step t x) i).support, z.2 ≤ i + z.1.draws * s.calls := by
  induction t using Nat.strong_induction_on generalizing x i with
  | ind t ih =>
    intro a ha
    have pureBound (v : Trace α) (h : a ∈ (Meter.record (pure v) i).support) :
        a.2 ≤ i + a.1.draws * s.calls := by
      have eq : a = (v,i) := h
      simp [eq]
    cases t with
    | zero => rw [run] at ha; exact pureBound _ ha
    | succ t =>
      rw [run] at ha
      cases e : step x <;> simp only [e] at ha
      case next y =>
        rw [record_map] at ha
        supp_cases ha with ⟨b,hb,rfl⟩
        simpa only [Trace.charge,zero_add] using ih t (by omega) y i b hb
      case draw k =>
        split at ha
        · rw [Meter.record_bind] at ha
          simp only [record_map] at ha
          supp_cases ha with ⟨z,hz,b,hb,rfl⟩
          have := Meter.bounded s.bounded.1 i z hz
          have := ih _ (by omega) (k z.1) z.2 b hb
          simp only [Trace.charge,add_mul,one_mul]
          omega
        exact pureBound _ ha
      all_goals exact pureBound _ ha

theorem mean_calls (t : ℕ) (x : σ) :
    (Meter.record (run step t x) 0).expectReal (fun z => (z.2 : ℝ)) ≤
      (run step t x).expectReal (fun a => (↑(a.draws*s.calls) : ℝ)) := by
  conv_rhs => rw [← Meter.erase (run step t x) 0,ProbComp.expectReal_map]
  exact ProbComp.expectReal_mono_on_support fun z hz =>
    Nat.cast_le.mpr (by simpa only [zero_add] using metered step t x 0 z hz)

end
end RAMLib.Online
