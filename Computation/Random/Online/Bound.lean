module
public import Computation.Random.Online.Score
import Mathlib.Tactic.Linarith

/-! Continuation rules for a clocked computation. `H` is the largest
horizon under consideration. Only a deadline test requires the caller to
reserve `need` instructions. This lets a single proof cover a deterministic
deadline, the exact law and expected costs at every finite horizon. -/
@[expose] public section
namespace RAMLib.Online
open Cslib
noncomputable section
variable {σ α : Type} {s : Source} {step : σ → Action s σ α} {x y : σ}
    {v : Score α} {H K T U n : ℕ} {A B : ℝ}

structure Bound (step : σ → Action s σ α) (v : Score α) (x : σ)
    (H need : ℕ) (price : ℝ) : Prop where
  nonneg : 0 ≤ price
  le : ∀ t, t ≤ H → (v.deadline = true → need ≤ t) → v.cost step t x ≤ price

namespace Bound

theorem mono (h : Bound step v x H T A) (clock : K ≤ H) (need : T ≤ U) (price : A ≤ B) :
    Bound step v x K U B :=
  ⟨h.nonneg.trans price,fun t ht d => (h.le t (ht.trans clock) (fun e => need.trans (d e))).trans price⟩

/-- For a deadline test the instruction and draw costs are already in
the clock. They contribute zero to the failure probability. The time
requirement stays unchanged, including the time spent sampling. -/
theorem deadline {q : ℕ} (h : Bound step v x H T (v.pay n q + A))
    (timed : v.deadline = true) : Bound step v x H T A := by
  simpa only [Score.pay,(v.limited timed).1,(v.limited timed).2.1,mul_zero,zero_add] using h

theorem relax (h : Bound step v x H T A) (d : v.deadline = false) :
    Bound step v x H U A :=
  ⟨h.nonneg,fun t ht _ => h.le t ht (by simp [d])⟩

theorem late (d : v.deadline = true) : Bound step v x H T 1 :=
  ⟨zero_le_one,fun t _ _ => v.small d t x⟩

theorem empty (d : v.deadline = false) : Bound step v x 0 T 0 := by
  refine ⟨le_rfl,fun t ht _ => ?_⟩
  rw [Nat.eq_zero_of_le_zero ht,v.zero d]

theorem next (e : step x = .next y) (h : Bound step v y H T A) :
    Bound step v x H (1+T) (v.pay 1 0+A) := by
  refine ⟨add_nonneg (v.pay_nn ..) h.nonneg,fun t ht d => ?_⟩
  cases t with
  | zero =>
    have no : v.deadline = false := Bool.eq_false_iff.mpr fun hd => by have := d hd; omega
    rw [v.zero no]
    exact add_nonneg (v.pay_nn ..) h.nonneg
  | succ t =>
    rw [v.next e]
    exact add_le_add le_rfl (h.le t (by omega) (fun hd => by have := d hd; omega))

theorem chain (path : Relation.RelatesInSteps (fun a b => step a = .next b) x y n)
    (h : Bound step v y H T A) : Bound step v x H (n+T) (v.pay n 0+A) := by
  induction path using Relation.RelatesInSteps.head_induction_on with
  | hrefl => simpa [Score.pay] using h
  | hhead first _ ih =>
    have b := next first ih
    rwa [← add_assoc,← add_assoc,← Score.pay_add,zero_add,add_comm 1] at b

theorem halt {a : α} (e : step x = .halt a) (nn : 0 ≤ A) (ha : v.reward (some a) ≤ A) :
    Bound step v x H 1 (v.pay 1 0+A) := by
  refine ⟨add_nonneg (v.pay_nn ..) nn,fun t _ d => ?_⟩
  cases t with
  | zero =>
    have no : v.deadline = false := Bool.eq_false_iff.mpr fun hd => by have := d hd; omega
    rw [v.zero no]
    exact add_nonneg (v.pay_nn ..) nn
  | succ t =>
    rw [Score.cost,run,e]
    simp only [ProbComp.expectReal_pure,Score.eval]
    exact add_le_add le_rfl ha

theorem draw {k : s.Digit → σ} (e : step x = .draw k) {f : s.Digit → ℝ}
    (h : ∀ j, Bound step v (k j) (H-1) T (f j)) :
    Bound step v x H (s.cost+1+T) (v.pay (s.cost+1) 1 + Random.mean f) := by
  have nn : 0 ≤ Random.mean f :=
    (Random.mean_const (α := s.Digit) 0).ge.trans (Random.mean_mono fun j => (h j).nonneg)
  have total := add_nonneg (v.pay_nn (s.cost+1) 1) nn
  refine ⟨total,fun t ht d => ?_⟩
  cases t with
  | zero =>
    have no : v.deadline = false := Bool.eq_false_iff.mpr fun hd => by have := d hd; omega
    rw [v.zero no]
    exact total
  | succ t =>
    by_cases fit : s.cost ≤ t
    · rw [v.draw e fit]
      exact add_le_add le_rfl (Random.mean_mono fun j =>
        (h j).le _ (by omega) (fun hd => by have := d hd; omega))
    have no : v.deadline = false := Bool.eq_false_iff.mpr fun hd => by have := d hd; omega
    exact (v.partial_draw e no (by omega)).trans (le_add_of_nonneg_right nn)

end Bound
end
end RAMLib.Online
