module
public import Algorithms.Machine.Randomness.Online.Assembly
public import Algorithms.Machine.Randomness.Online.Score

/-! Deadline loss along deterministic paths in a randomized program.
A timeout and a machine fault both have loss one. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib
variable {s : Source} {r : ℕ}

/-- An enclosing program and its terminal loss function. -/
structure Trial (r : ℕ) where
  code : Program r
  loss : Exit r → ℝ
  bound : ∀ x, loss x ≤ 1

namespace Trial
variable (p : Trial r) {x y : State r} {t n : ℕ}

def risk (s : Source) (t : ℕ) (x : State r) :=
  (Score.timed p.loss p.bound).cost (step s p.code) t x

theorem le_one (s : Source) (t : ℕ) (x : State r) : p.risk s t x ≤ 1 :=
  (Score.timed p.loss p.bound).small rfl t x

@[simp] theorem zero (s : Source) (x : State r) : p.risk s 0 x = 1 := by
  simp [risk,Score.cost,run,ProbComp.expectReal_pure,Score.eval,Score.pay,Score.timed,timeout]

theorem next (e : step s p.code x = .next y) (t : ℕ) :
    p.risk s (t+1) x = p.risk s t y := by
  unfold risk
  rw [Score.next _ e]
  simp [Score.pay,Score.timed]

theorem path (h : Path s p.code x y n) (ok : n ≤ t) :
    p.risk s t x = p.risk s (t-n) y := by
  induction h using Relation.RelatesInSteps.head_induction_on generalizing t with
  | hrefl => rfl
  | hhead first _ ih =>
    cases t with
    | zero => omega
    | succ t => rw [p.next first,ih (by omega),Nat.succ_sub_succ_eq_sub]

theorem short (h : Path s p.code x y n) (lt : t < n) : p.risk s t x = 1 := by
  induction h using Relation.RelatesInSteps.head_induction_on generalizing t with
  | hrefl => omega
  | hhead first _ ih =>
    cases t with
    | zero => apply zero
    | succ t => rw [p.next first,ih (by omega)]

theorem fault (e : step s p.code x = .fault) (t : ℕ) : p.risk s t x = 1 := by
  cases t with
  | zero => apply zero
  | succ t => simp [risk,Score.cost,run,e,ProbComp.expectReal_pure,Score.eval,Score.pay,
      Score.timed,timeout]

theorem halt {a : Exit r} (e : step s p.code x = .halt a) (pos : 0 < t) :
    p.risk s t x = p.loss a := by
  cases t with
  | zero => omega
  | succ t => simp [risk,Score.cost,run,e,ProbComp.expectReal_pure,Score.eval,Score.pay,Score.timed]

theorem draw {k : s.Digit → State r} (e : step s p.code x = .draw k) (ok : s.cost+1 ≤ t) :
    p.risk s t x = Random.mean (fun j => p.risk s (t-(s.cost+1)) (k j)) := by
  cases t with
  | zero => omega
  | succ t =>
    unfold risk
    rw [Score.draw _ e (by omega),Nat.succ_sub_succ_eq_sub]
    simp [Score.pay,Score.timed]

theorem short_draw {k : s.Digit → State r} (e : step s p.code x = .draw k) (lt : t < s.cost+1) :
    p.risk s t x = 1 := by
  cases t with
  | zero => apply zero
  | succ t =>
    simp [risk,Score.cost,run,e,show ¬s.cost ≤ t by omega,ProbComp.expectReal_pure,
      Score.eval,Score.pay,Score.timed,timeout]
end Trial

theorem branch_fault {p : Program r} {i l : ℕ} {x : Data r} {c : GenericRAM.Cond GenericRAM.Algebraic.real r}
    (h : p[i]? = some (.inl (.branch c l))) (here : i < 2^s.width) (e : c.eval s.width x = none) :
    step s p (i,x) = .fault := by
  simp [step,h,GenericRAM.step,here,erase,e]

theorem op_fault {p : Program r} {i : ℕ} {x : Data r} {o : GenericRAM.Op GenericRAM.Algebraic.real r}
    (h : p[i]? = some (.inl (.op o))) (here : i < 2^s.width) (e : o.eval s.width x = none) :
    step s p (i,x) = .fault := by
  simp [step,h,GenericRAM.step,here,erase,e]

end RAMLib.Online.Flat
