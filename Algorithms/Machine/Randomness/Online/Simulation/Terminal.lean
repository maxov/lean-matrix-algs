module
public import Algorithms.Machine.Randomness.Online.Simulation.Compare
public import Algorithms.Machine.Randomness.Online.Contract
public import Algorithms.Machine.Randomness.Online.Extend

/-! Use a standalone deadline theorem for a block that will be
followed by a continuation in the compiled program. A successful
exit may reserve a nonzero loss for that continuation. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib GenericRAM.Algebraic
namespace Trial
variable {s : Source} {r q t : ℕ} {a : Block r} {out : Fin r} {x : Data r}
    {P : Exit r → Prop} {δ : ℝ} {z : Trial q} {y : State q}

open Classical in
def check (a : Block r) (out : Fin r) (P : Exit r → Prop) (δ : ℝ) : Trial r :=
  ⟨a.program out,fun v => if P v then min δ 1 else 1,fun _ => by split <;> simp⟩

def score (p : Trial r) := Score.timed p.loss p.bound

theorem success {H : ℕ} (fit : a.size < 2^s.width)
    (valid : real.validMove s.width (x.regs out) = true) (good : P (x.regs out,x)) (nn : 0 ≤ δ) :
    Bound (step s (a.program out)) (check a out P δ).score (a.size,x) H 1 δ := by
  have h := Bound.halt (v := (check a out P δ).score) (H := H)
    (a.halt out fit valid) nn (by simp [score,Score.timed,check,good])
  simpa only [score,Score.timed,Score.pay,mul_zero,add_zero,zero_add] using h

theorem continue_check {u : ℕ} (fit : a.size < 2^s.width)
    (next : 0 < t → real.validMove s.width (x.regs out) = true →
      P (x.regs out,x) → z.risk s u y ≤ δ) :
    z.risk s u y ≤ (check a out P δ).risk s t (a.size,x) := by
  by_cases late : t = 0
  · rw [late,zero]; apply le_one
  have pos := Nat.pos_of_ne_zero late
  by_cases valid : real.validMove s.width (x.regs out) = true
  · rw [Trial.halt _ (a.halt out fit valid) pos]
    by_cases good : P (x.regs out,x)
    · simpa [check,good] using le_min (next pos valid good) (z.le_one s u y)
    simpa [check,good] using z.le_one s u y
  have bad : step s (check a out P δ).code (a.size,x) = .fault := by
    have head : (a.program out)[a.size]? = some (.inl (.halt out)) := by simp [Block.program]
    simp only [real,model] at valid
    simp [check,step,head,GenericRAM.step,fit,erase,valid]
  rw [Trial.fault _ bad]; apply le_one

theorem check_zero (s : Source) (a : Block r) (out : Fin r) (P : Exit r → Prop)
    (t : ℕ) (x : State r) :
    (check a out P 0).risk s t x = (run (step s (a.program out)) t x).expectReal
      (fun a => a.result.elim 1 (fun y => Random.miss (P y))) := by
  rw [← failureScore_cost]
  have eq : (check a out P 0).score = failureScore P := by
    have e : (check a out P 0).loss = (fun z => Random.miss (P z)) := by
      funext z; simp [check,Random.miss]
    unfold score failureScore
    congr 1
  exact congrArg (fun v : Score (Exit r) => v.cost (step s (a.program out)) t x) eq

end Trial
end RAMLib.Online.Flat
