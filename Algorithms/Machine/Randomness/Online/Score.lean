module
public import Algorithms.Machine.Randomness.Online.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One backward proof can measure time, count requests or test a terminal
event. In deadline mode an unfinished computation can score up to one.
Otherwise a short clock earns no terminal reward. -/
@[expose] public section
namespace RAMLib.Online
open Cslib
noncomputable section

structure Score (α : Type) where
  cpu : ℝ
  digit : ℝ
  reward : Option α → ℝ
  deadline : Bool
  cpu_nn : 0 ≤ cpu
  digit_nn : 0 ≤ digit
  short : deadline = false → reward none = 0
  limited : deadline = true → cpu = 0 ∧ digit = 0 ∧ ∀ a, reward a ≤ 1

namespace Score
variable {σ α : Type} {s : Source} (v : Score α)

def time : Score α := ⟨1,0,fun _ => 0,false,zero_le_one,le_rfl,fun _ => rfl,by simp⟩

def requests : Score α := ⟨0,1,fun _ => 0,false,le_rfl,zero_le_one,fun _ => rfl,by simp⟩

def test (f : α → ℝ) : Score α :=
  ⟨0,0,fun a => a.elim 0 f,false,le_rfl,le_rfl,fun _ => rfl,by simp⟩

def timed (f : α → ℝ) (hi : ∀ a, f a ≤ 1) : Score α :=
  ⟨0,0,fun a => a.elim 1 f,true,le_rfl,le_rfl,by simp,fun _ =>
    ⟨rfl,rfl,fun a => by cases a <;> simp [hi]⟩⟩

def pay (t d : ℕ) := t * v.cpu + d * v.digit
def eval (a : Trace α) := v.pay a.time a.draws + v.reward a.result

theorem pay_nn (t d : ℕ) : 0 ≤ v.pay t d :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) v.cpu_nn) (mul_nonneg (Nat.cast_nonneg _) v.digit_nn)

theorem pay_mono {a b c d : ℕ} (t : a ≤ c) (r : b ≤ d) : v.pay a b ≤ v.pay c d :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t) v.cpu_nn)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r) v.digit_nn)

theorem pay_add (a b c d : ℕ) : v.pay (a+c) (b+d) = v.pay a b + v.pay c d := by
  unfold pay
  push_cast
  ring

theorem charge (t d : ℕ) (m : ProbComp (Trace α)) :
    (Trace.charge t d <$> m).expectReal v.eval = v.pay t d + m.expectReal v.eval := by
  rw [ProbComp.expectReal_map]
  unfold eval
  simp only [Trace.charge,pay_add,add_assoc,ProbComp.expectReal_add,ProbComp.expectReal_const]

variable {step : σ → Action s σ α} {x y : σ} {k : s.Digit → σ}

def cost (step : σ → Action s σ α) (t : ℕ) (x : σ) :=
  (run step t x).expectReal v.eval

theorem next (h : step x = .next y) (t : ℕ) :
    v.cost step (t+1) x = v.pay 1 0 + v.cost step t y := by
  rw [cost,run,h]; exact v.charge ..

theorem draw (h : step x = .draw k) {t : ℕ} (fit : s.cost ≤ t) :
    v.cost step (t+1) x = v.pay (s.cost+1) 1 +
      Random.mean (fun j => v.cost step (t-s.cost) (k j)) := by
  rw [cost,run,h]
  simp only [ite_eq_left fit,ProbComp.expectReal_bind,charge,ProbComp.expectReal_add,
    ProbComp.expectReal_const,Source.law,cost]

theorem small (d : v.deadline = true) (t : ℕ) (x : σ) : v.cost step t x ≤ 1 := by
  obtain ⟨cpu,dig,bound⟩ := v.limited d
  refine (ProbComp.expectReal_mono_on_support ?_).trans (ProbComp.expectReal_const _ 1).le
  intro a _
  simp [eval,pay,cpu,dig,bound]

theorem zero (d : v.deadline = false) (x : σ) : v.cost step 0 x = 0 := by
  simp [cost,run,ProbComp.expectReal_pure,timeout,eval,pay,v.short d]

theorem partial_draw (h : step x = .draw k) (d : v.deadline = false)
    {t : ℕ} (short : t < s.cost) :
    v.cost step (t+1) x ≤ v.pay (s.cost+1) 1 := by
  rw [cost,run,h]
  simp only [ite_eq_right short.not_ge,ProbComp.expectReal_pure,eval,timeout,v.short d,add_zero]
  exact v.pay_mono (by omega) (Nat.zero_le _)

@[simp] theorem time_eval (a : Trace α) : time.eval a = (a.time:ℝ) := by simp [eval,pay,time]
@[simp] theorem requests_eval (a : Trace α) : requests.eval a = (a.draws:ℝ) := by
  simp [eval,pay,requests]
@[simp] theorem test_eval (f : α → ℝ) (a : Trace α) : (test f).eval a = observed f a := by
  simp [eval,pay,test,observed]

end Score
end
end RAMLib.Online
