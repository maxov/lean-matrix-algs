module
public import Algorithms.Machine.Randomness.Online.Contract
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Nonnegative terminal costs of an unbounded execution. A longer
clock preserves every completed contribution. Uniform bounds therefore
certify integrability and convergence to the actual mean. -/
@[expose] public section
namespace RAMLib.Online
open Cslib Filter Topology
noncomputable section
variable {σ α : Type} {s : Source} {step : σ → Action s σ α} {x : σ}

def terminal (f : α → ℕ → ℕ → ℝ) (z : Trace α) :=
  z.result.elim 0 (fun a => f a z.time z.draws)

def partialMean (step : σ → Action s σ α) (x : σ) (f : α → ℕ → ℕ → ℝ) (t : ℕ) :=
  (run step t x).expectReal (terminal f)

theorem partial_nn (f : α → ℕ → ℕ → ℝ) (nn : ∀ a i j, 0 ≤ f a i j) (t : ℕ) :
    0 ≤ partialMean step x f t := by
  refine (ProbComp.expectReal_const _ 0).ge.trans (ProbComp.expectReal_mono_on_support ?_)
  intro z _
  cases e : z.result <;> simp [terminal,e,nn]

theorem partial_mono (step : σ → Action s σ α) (x : σ)
    (f : α → ℕ → ℕ → ℝ) (nn : ∀ a i j, 0 ≤ f a i j) :
    Monotone (partialMean step x f) := by
  intro t u le
  induction t using Nat.strong_induction_on generalizing x f u with
  | ind t ih =>
    cases t with
    | zero =>
      have h : partialMean step x f 0 = 0 := by simp [partialMean,run,ProbComp.expectReal_pure,terminal,timeout]
      rw [h]
      exact partial_nn f nn u
    | succ t =>
      cases u with
      | zero => omega
      | succ u =>
        unfold partialMean
        conv_lhs => rw [run]
        conv_rhs => rw [run]
        cases step x with
        | fault | halt => simp [ProbComp.expectReal_pure,terminal,timeout]
        | next y =>
          rw [ProbComp.expectReal_map,ProbComp.expectReal_map]
          exact ih t (by omega) y (fun a i j => f a (1+i) (0+j)) (fun _ _ _ => nn ..) (by omega : t ≤ u)
        | draw k =>
          dsimp only
          by_cases h : s.cost ≤ t
          · simp only [ite_eq_left h,ite_eq_left (show s.cost ≤ u by omega),
              ProbComp.expectReal_bind,ProbComp.expectReal_map]
            apply ProbComp.expectReal_mono_on_support
            intro a _
            exact ih (t-s.cost) (by omega) (k a) (fun b i j => f b (s.cost+1+i) (1+j))
              (fun _ _ _ => nn ..) (by omega : t-s.cost ≤ u-s.cost)
          rw [ite_eq_right h,ProbComp.expectReal_pure]
          refine (ProbComp.expectReal_const _ 0).ge.trans (ProbComp.expectReal_mono_on_support ?_)
          intro z _
          cases e : z.result <;> simp [terminal,e,nn]

/-- Both a finite bound and the limit it bounds. -/
def Expected (step : σ → Action s σ α) (x : σ) (f : α → ℕ → ℕ → ℝ) (B : ℝ) :=
  ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ B ∧ Tendsto (partialMean step x f) atTop (𝓝 μ)

theorem expected {f : α → ℕ → ℕ → ℝ} {B : ℝ} (nn : ∀ a i j, 0 ≤ f a i j)
    (le : ∀ t, partialMean step x f t ≤ B) : Expected step x f B := by
  have bdd : BddAbove (Set.range (partialMean step x f)) := ⟨B,by rintro _ ⟨i,rfl⟩; exact le i⟩
  exact ⟨_,(partial_nn f nn 0).trans (le_ciSup bdd 0),ciSup_le le,
    tendsto_atTop_ciSup (partial_mono step x f nn) bdd⟩

theorem AverageTime.expected {T : ℝ} (h : AverageTime step x T) :
    Expected step x (fun _ i _ => i) T := by
  apply Online.expected (by intros; simp)
  intro t
  refine (ProbComp.expectReal_mono_on_support ?_).trans (h t)
  intro z _
  cases e : z.result <;> simp [terminal,e]

theorem Contract.expected_draws {β : Type} {law : (β → ℝ) → ℝ} {rep : β → α → Prop}
    {T Q B : ℕ} {δ : ℝ} (h : Contract step x law rep T Q B δ) :
    Expected step x (fun _ _ j => (j*s.calls:ℕ)) (↑(Q*s.calls:ℕ)) := by
  apply Online.expected (by intros; exact Nat.cast_nonneg _)
  intro t
  have le := mul_le_mul_of_nonneg_left (h.mean_draws t) (Nat.cast_nonneg (α := ℝ) s.calls)
  rw [← ProbComp.expectReal_mul_left,mul_comm (s.calls:ℝ),← Nat.cast_mul] at le
  refine (ProbComp.expectReal_mono_on_support ?_).trans le
  intro z _
  cases e : z.result <;> simp [terminal,e,mul_comm]
  exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end
end RAMLib.Online
