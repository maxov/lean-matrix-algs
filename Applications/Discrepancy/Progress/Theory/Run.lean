import Applications.Discrepancy.Analysis.Theory.Cauchy
import Applications.Discrepancy.Progress.Theory.StepCount

/-!
# From holomorphic comparison paths to finite search

This module joins the analytic estimates to the actual search and iteration
functions. It is conditional on candidate generation, the stated disk
models and exact tests. It does not assume Taylor bounds or progress.
The state type is understood to include feasibility.
-/

namespace MatrixDiscrepancy.StepCount
universe u

variable {α : Type u} (m : Machine α) (B : ℕ)

/-- The disk models need only be constructed for the scale and state at
hand. In particular, no continuity of the rounding rule is required. -/
def Models (x : α) (k : ℕ) : Prop :=
  (∃ y f, (true, y) ∈ m.trials x k ∧ DiskModel B f ∧
    realPath f 0 = m.potential x ∧ m.potential y ≤ realPath f (step k) - 8) ∨
  (∃ y z f g, (false, y) ∈ m.trials x k ∧ (false, z) ∈ m.trials x k ∧
    DiskModel B f ∧ DiskModel B g ∧
    realPath f 0 = m.potential x ∧ realPath g 0 = m.potential x ∧
    deriv (realPath f) 0 = -deriv (realPath g) 0 ∧
    deriv (deriv (realPath f)) 0 ≤ -1 / (48 * (B:ℝ)) ∧
    deriv (deriv (realPath g)) 0 ≤ -1 / (48 * (B:ℝ)) ∧
    m.potential y ≤ realPath f (step k) ∧ m.potential z ≤ realPath g (step k))

structure AnalyticSearch : Prop where
  large : 18 ≤ B
  nonneg : ∀ x, 0 ≤ m.potential x
  exact_test : ∀ x k t, t ∈ m.trials x k → (m.test x k t = true ↔
    (if t.1 then 1 else step k ^ 2 / (500 * (B:ℝ))) ≤ m.potential x - m.potential t.2)
  models : ∀ x, m.done x = false → m.potential x ≤ B →
    ∀ k, 2 ≤ k → step k ≤ 1 / (2 * (B:ℝ)^9) → Models m B x k

variable {m B} {x y : α}

theorem AnalyticSearch.valid (a : AnalyticSearch m B) : Valid m B := by
  refine ⟨a.large, a.nonneg, a.exact_test, ?_⟩
  intro x hd hx k hk hs
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B from lt_of_lt_of_le (by decide) a.large)
  rcases a.models x hd hx k hk hs with
    ⟨y, f, hy, hf, h0, he⟩ | ⟨y, z, f, g, hy, hz, hf, hg, hf0, hg0, hop, hf2, hg2, hu, hv⟩
  · exact Or.inl ⟨y, hy, freeze_estimate hb (step_pos k).le hs hf h0 he⟩
  · exact Or.inr ⟨y, z, hy, hz,
      paired_estimate hb (step_pos k).le hs hf hg hf0 hg0 hop hf2 hg2 hu hv⟩

/-- The bounded program returns a terminal state, with the stated update cap. -/
theorem analytic_terminates (a : AnalyticSearch m B) (hx : m.potential x ≤ B) :
    ∃ n y, run m B (2000 * B^66) x = some (n,y) ∧
      n ≤ 2000 * B^66 ∧ m.done y = true ∧ m.potential y ≤ B :=
  terminates a.valid hx

/-- States visited by zero or more successive first-success updates. -/
inductive Visited (m : Machine α) (B : ℕ) (x : α) : α → Prop where
  | start : Visited m B x x
  | next {y z : α} {k : ℕ} {b : Bool} (prev : Visited m B x y)
      (openState : m.done y = false) (hs : search m B y = some (k,b,z)) : Visited m B x z

theorem visited_output {fuel n : ℕ} {initial : α}
    (hv : Visited m B initial x) (hr : run m B fuel x = some (n,y)) :
    Visited m B initial y := by
  induction fuel generalizing n x y with
  | zero =>
    cases hd : m.done x <;> simp [run, hd] at hr
    exact hr.2 ▸ hv
  | succ fuel ih =>
    cases hd : m.done x with
    | true =>
      simp [run, hd] at hr
      exact hr.2 ▸ hv
    | false =>
      cases hs : search m B x with
      | none => simp [run, hd, hs] at hr
      | some r =>
        obtain ⟨k, b, z⟩ := r
        cases hz : run m B fuel z with
        | none => simp [run, hd, hs, hz] at hr
        | some r =>
          obtain ⟨j, w⟩ := r
          simp [run, hd, hs, hz] at hr
          exact hr.2 ▸ ih (hv.next hd hs) hz

end MatrixDiscrepancy.StepCount
