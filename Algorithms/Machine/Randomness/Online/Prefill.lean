module
public import Algorithms.Machine.Randomness.Online.Buffer

/-! Attach a deterministic RAM computation to an online sampler.
The prefix can have data-dependent running time. It consumes no draws. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic Flat Random
noncomputable section

theorem Contract.prepend {σ α β : Type} {s : Source} {step : σ → Action s σ α} {x y : σ}
    {law : (β → ℝ) → ℝ} {rep : β → α → Prop} {T Q B n k : ℕ} {δ : ℝ}
    (c : Contract step y law rep T Q B δ)
    (path : Relation.RelatesInSteps (fun a b => step a = .next b) x y n) (le : n ≤ k) :
    Contract step x law rep (k+T) Q (k+B) δ := by
  refine ⟨c.zero,fun v H f nn ok => ?_⟩
  apply (Bound.chain path (c.bound v H f nn ok)).mono le_rfl (Nat.add_le_add_right le _)
  have h := v.pay_mono le (le_refl 0)
  rw [show v.pay (k+T) Q = v.pay k 0 + v.pay T Q by rw [← Score.pay_add,zero_add]]
  rw [← add_assoc,← add_assoc,add_comm (v.pay n 0),add_assoc (law f) (v.pay n 0)]
  exact add_le_add (add_le_add le_rfl (add_le_add h le_rfl)) le_rfl

namespace Buffer
variable {r n p T : ℕ} {s : Source} {x y : Data r}
    {a : Fin 6 ↪ Fin r} {c : CPU r}

def after (c : CPU r) (a : Fin 6 ↪ Fin r) : Block r := .seq (.cpu c) (fill a)

theorem after_contract {α : Type} [Fintype α] (L : Words.Layout n s.bits α)
    (exec : GenericRAM.ExecWithin s.width c x y T) (h : Input s a p n y)
    (fit : (after c a).size < 2^s.width) :
    Contract (step s ((after c a).program (a 0))) (0,x) mean (Output s a p y L)
      (T+time s n) n (T+time s n) 0 := by
  have place := Placed.top (s := s) (after c a) (a 0) fit
  obtain ⟨j,le,run⟩ := exec
  apply Contract.prepend _ (place.left.cpu run) le
  apply tail_contract L h place.right
  intro z valid
  rw [zero_add]
  exact (after c a).halt _ fit valid

end Buffer
end
end RAMLib.Online
