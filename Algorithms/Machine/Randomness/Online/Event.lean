module
public import Algorithms.Machine.Randomness.Online.Contract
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

end
end RAMLib.Online.Contract
