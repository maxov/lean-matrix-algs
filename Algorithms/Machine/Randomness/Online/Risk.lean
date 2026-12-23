module
public import Algorithms.Machine.Randomness.Online.Event

/-! Add the failure probability of a continuation chosen after an online
program halts. The continuation may use a different probability space. -/
@[expose] public section
namespace RAMLib.Online
open Cslib Random

theorem continuation_risk {α : Type} {z : ProbComp (Trace α)} {P : α → Prop} {ε δ : ℝ}
    (first : z.expectReal (fun a => a.result.elim 1 (fun y => miss (P y))) ≤ ε)
    (risk : α → ℝ) (nn : 0 ≤ δ) (bound : ∀ y, risk y ≤ 1)
    (good : ∀ y, P y → risk y ≤ δ) :
    z.expectReal (fun a => a.result.elim 1 risk) ≤ ε + δ := by
  refine le_trans ?_ (add_le_add_left first δ)
  rw [← ProbComp.expectReal_const z δ, ← ProbComp.expectReal_add]
  apply ProbComp.expectReal_mono_on_support
  intro a _
  cases e : a.result with
  | none => exact le_add_of_nonneg_right nn
  | some y =>
    by_cases ok : P y
    · simpa [miss,ok] using good y ok
    simpa [miss,ok] using (bound y).trans (le_add_of_nonneg_right nn)

/-- Select a certified continuation separately for each good exit,
charging unit loss on every unsuccessful exit. -/
theorem exists_continuation {α : Type} {z : ProbComp (Trace α)} {P : α → Prop} {ε δ : ℝ}
    (first : z.expectReal (fun a => a.result.elim 1 (fun y => miss (P y))) ≤ ε)
    (nn : 0 ≤ δ) (small : δ ≤ 1) (Q : α → ℝ → Prop)
    (good : ∀ y, P y → ∃ x, Q y x ∧ x ≤ δ) :
    ∃ loss : α → ℝ, (∀ y, P y → Q y (loss y)) ∧ (∀ y, ¬ P y → loss y = 1) ∧
      z.expectReal (fun a => a.result.elim 1 loss) ≤ ε + δ := by
  have pick (y : α) : ∃ x, (P y → Q y x ∧ x ≤ δ) ∧ (¬ P y → x = 1) := by
    by_cases ok : P y
    · obtain ⟨x,h⟩ := good y ok
      exact ⟨x,fun _ => h,fun bad => (bad ok).elim⟩
    exact ⟨1,fun h => (ok h).elim,fun _ => rfl⟩
  choose loss facts using pick
  refine ⟨loss,fun y ok => ((facts y).1 ok).1,fun y => (facts y).2,
    continuation_risk first loss nn ?_ (fun y ok => ((facts y).1 ok).2)⟩
  intro y
  by_cases ok : P y
  · exact ((facts y).1 ok).2.trans small
  exact ((facts y).2 ok).le

end RAMLib.Online
