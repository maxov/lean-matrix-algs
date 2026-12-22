module
public import Algorithms.Machine.Randomness.Online.Quiet
public import Algorithms.Machine.Randomness.Online.Prefill

/-! Run a deterministic continuation from the state left by a batch of
random digits. Its time bound may be conditional on the sampled table. -/
@[expose] public section
namespace RAMLib.Online.Buffer
open Cslib GenericRAM.Algebraic Flat Random
noncomputable section
variable {r n p U T H : ℕ} {s : Source} {x y z : Data r}
    {a : Fin 6 ↪ Fin r} {c d : CPU r} {out : Fin r} {v : Score (Exit r)}

def pipeline (c : CPU r) (a : Fin 6 ↪ Fin r) (d : CPU r) : Block r :=
  .seq (after c a) (.cpu d)

theorem after_bound {α : Type} [Fintype α] (L : Words.Layout n s.bits α)
    (exec : GenericRAM.ExecWithin s.width c x y U) (h : Input s a p n y)
    (fit : (pipeline c a d).size < 2^s.width) (f : α → ℝ)
    (done : ∀ t z, Prefix s a p y n t z →
      Bound (step s ((pipeline c a d).program out)) v ((after c a).size,z) H T (f (L t))) :
    Bound (step s ((pipeline c a d).program out)) v (0,x) H
      (U+(batchTime s 3 n+T)) (v.pay (U+batchTime s 3 n) n + mean f) := by
  have place := Placed.top (s := s) (pipeline c a d) out fit
  obtain ⟨j,le,run⟩ := exec
  have b := fill_spec (v := v) (H := H) (T := T) L h place.left.right f (by
    intro t z hz
    simpa only [after,Block.size,zero_add] using done t z hz)
  apply (Bound.chain (place.left.left.cpu run) b).mono le_rfl (Nat.add_le_add_right le _)
  rw [← add_assoc,← Score.pay_add,zero_add]
  exact add_le_add (v.pay_mono (Nat.add_le_add_right le _) le_rfl) le_rfl

theorem pipeline_requests {α : Type} [Fintype α] (L : Words.Layout n s.bits α)
    (exec : GenericRAM.ExecWithin s.width c x y U) (h : Input s a p n y)
    (fit : (pipeline c a d).size < 2^s.width) (out : Fin r) (clock : ℕ) :
    (run (step s ((pipeline c a d).program out)) clock (0,x)).expectReal
      (fun z => (z.draws:ℝ)) ≤ n := by
  let _ : Nonempty α := ⟨L (fun _ => 0)⟩
  have b := (after_bound (v := .requests) (out := out) (H := clock) (T := 0)
    L exec h fit (fun _ => 0) (fun _ _ _ =>
      (quiet_cpu (after c a) d out).requests le_rfl)).le clock le_rfl (by simp [Score.requests])
  rw [Score.cost,show Score.requests.eval (α := Exit r) = _ from funext Score.requests_eval] at b
  simpa [Score.pay,Score.requests,mean_const] using b

end
end RAMLib.Online.Buffer
