module
public import Algorithms.Machine.Randomness.Online.Space
public import Algorithms.Foundations.Probability.Uniform

/-! Transfer a mathematical success event to the deadline of an online
program. Missing output counts as failure. -/
@[expose] public section
namespace RAMLib.Online.Contract
open Cslib Random
noncomputable section
variable {σ α β : Type} {s : Source} {step : σ → Action s σ α} {x : σ}
    {law : (β → ℝ) → ℝ} {rep : β → α → Prop} {T Q B : ℕ} {δ : ℝ}

theorem event (c : Contract step x law rep T Q B δ) (P : β → Prop)
    (R : α → Prop) (ok : ∀ i a, rep i a → P i → R a) :
    (run step B x).expectReal (fun z => z.result.elim 1 (fun a => miss (R a))) ≤
      law (fun i => miss (P i)) + δ := by
  apply c.deadline _ _ _ _ _ _ le_rfl
  · intro i; unfold miss; split <;> simp
  · intro a; unfold miss; split <;> simp
  intro i a h
  unfold miss
  split_ifs <;> grind

/-- Report the resources and success of a flat RAM program together, including
the source's private memory. Each draw here is a single fair query. -/
theorem coins {r w : ℕ} {wide : 2^1 < 2^w} {p : Flat.Program r} {start : Flat.State r}
    {post : β → Flat.Exit r → Prop} {ε : ℝ}
    (c : Contract (Flat.step ⟨.word,w,1,wide⟩ p) start law post T Q B 0)
    (P : β → Prop) (R : Flat.Exit r → Prop)
    (risk : law (fun i => miss (P i)) ≤ ε) (ok : ∀ i a, post i a → P i → R a) :
    let src : Source := ⟨.word,w,1,wide⟩
    let z := run (Flat.step src p) B start
    Workspace src p start B (B+9) ∧
    OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ Q ∧
    z.expectReal (fun a => a.result.elim 1 (fun y => miss (R y))) ≤ ε := by
  let src : Source := ⟨.word,w,1,wide⟩
  refine ⟨workspace src p start B,allowed (Flat.step src p) B start,?_,?_⟩
  · have q := c.mean_queries B
    rw [show (⟨.word,w,1,wide⟩ : Source).calls = 1 from rfl,mul_one] at q
    exact q
  exact (c.event P R ok).trans (by rw [add_zero]; exact risk)

end
end RAMLib.Online.Contract
