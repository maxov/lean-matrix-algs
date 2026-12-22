module
public import Algorithms.Machine.Randomness.Online.Continuation
public import Algorithms.Machine.Randomness.Online.Event

/-! One deadline for preparation, sampling and deterministic processing.
A failed sample may fault or time out. Its entire probability is already
charged to the failure event. -/
@[expose] public section
namespace RAMLib.Online.Buffer
open Cslib GenericRAM.Algebraic Flat Random
noncomputable section
variable {r n p U T H : ℕ} {s : Source} {x y z : Data r}
    {a : Fin 6 ↪ Fin r} {c d : CPU r} {out : Fin r} {v : Score (Exit r)}

def deadline (s : Source) (U n T : ℕ) := U+(batchTime s 3 n+(T+1))

theorem pipeline_event {α : Type} [Fintype α] (L : Words.Layout n s.bits α)
    (exec : GenericRAM.ExecWithin s.width c x y U) (h : Input s a p n y)
    (fit : (pipeline c a d).size < 2^s.width) (out : Fin r) (P : α → Prop) (R : Exit r → Prop)
    (ok : ∀ t z, Prefix s a p y n t z → P (L t) →
      ∃ u, GenericRAM.ExecWithin s.width d z u T ∧
        real.validMove s.width (u.regs out) = true ∧ R (u.regs out,u)) :
    (run (step s ((pipeline c a d).program out)) (deadline s U n T) (0,x)).expectReal
      (fun a => a.result.elim 1 (fun z => miss (R z))) ≤ mean (fun t => miss (P t)) := by
  let v := Score.timed (fun z => miss (R z)) (by intro z; unfold miss; split <;> simp)
  let B := deadline s U n T
  have place := (Placed.top (s := s) (pipeline c a d) out fit).right
  rw [zero_add] at place
  have check (t z) (hz : Prefix s a p y n t z) :
      Bound (step s ((pipeline c a d).program out)) v ((after c a).size,z) B (T+1)
        (miss (P (L t))) := by
    by_cases good : P (L t)
    · obtain ⟨u,⟨j,le,run⟩,valid,post⟩ := ok t z hz good
      have stop := (pipeline c a d).halt out fit valid
      have last := Bound.halt (H := B) (v := v) stop (le_refl (0:ℝ))
        (by simp [v,Score.timed,miss,post])
      apply (Bound.chain (place.cpu run) last).mono le_rfl (Nat.add_le_add_right le _)
      simp [v,Score.timed,Score.pay,miss,good]
    simp only [miss,good,ite_false]
    exact Bound.late rfl
  have b := (after_bound L exec h fit (fun t => miss (P t)) check).le B le_rfl (fun _ => le_rfl)
  have e : v.eval = fun a => a.result.elim 1 (fun z => miss (R z)) := by
    funext a; simp [v,Score.timed,Score.eval,Score.pay]
  rw [Score.cost,e] at b
  simpa only [v,Score.pay,Score.timed,mul_zero,add_zero,zero_add] using b

theorem pipeline_coins {α : Type} [Fintype α] {w : ℕ} {wide : 2^1 < 2^w} {ε : ℝ}
    (L : Words.Layout n 1 α) (exec : GenericRAM.ExecWithin w c x y U)
    (h : Input ⟨.word,w,1,wide⟩ a p n y)
    (fit : (pipeline c a d).size < 2^w) (out : Fin r) (P : α → Prop) (R : Exit r → Prop)
    (risk : mean (fun t => miss (P t)) ≤ ε)
    (ok : ∀ t z, Prefix ⟨.word,w,1,wide⟩ a p y n t z → P (L t) →
      ∃ u, GenericRAM.ExecWithin w d z u T ∧
        real.validMove w (u.regs out) = true ∧ R (u.regs out,u)) :
    let src : Source := ⟨.word,w,1,wide⟩
    let prog := (pipeline c a d).program out
    let B := deadline src U n T
    let z := run (step src prog) B (0,x)
    Workspace src prog (0,x) B (B+9) ∧ OracleComp.QueriesSatisfy (· = 1) z ∧
    (Meter.record z 0).expectReal (fun a => (a.2:ℝ)) ≤ n ∧
    z.expectReal (fun a => a.result.elim 1 (fun z => miss (R z))) ≤ ε := by
  let src : Source := ⟨.word,w,1,wide⟩
  let prog := (pipeline c a d).program out
  let B := deadline src U n T
  refine ⟨workspace src prog (0,x) B,allowed (step src prog) B (0,x),?_,
    (pipeline_event L exec h fit out P R ok).trans risk⟩
  apply (mean_calls (step src prog) B (0,x)).trans
  simpa only [show src.calls = 1 from rfl,mul_one] using
    pipeline_requests L exec h fit out B

end
end RAMLib.Online.Buffer
