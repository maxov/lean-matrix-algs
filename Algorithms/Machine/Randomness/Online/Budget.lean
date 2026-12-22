module
public import Algorithms.Machine.Randomness.Online.Weighted.Cost
import Mathlib.Tactic.Linarith

/-! A deadline shared across adaptive calls. An instruction allowance
can depend on a returned index. If a path exceeds the common budget,
the final continuation must pay one in deadline mode. Mean time and
exact-law tests still follow the entire path. -/
@[expose] public section
namespace RAMLib.Online
open Cslib Flat Random
noncomputable section
variable {σ α : Type} {s : Source} {step : σ → Action s σ α} {x y : σ}
    {v : Score α} {H B u n : ℕ} {A C : ℝ}

structure Budget (step : σ → Action s σ α) (v : Score α) (x : σ)
    (H B used : ℕ) (price : ℝ) : Prop where
  run : Bound step v x H (B-used) price
  late : v.deadline = true → B < used → 1 ≤ price

namespace Budget

theorem nonneg (h : Budget step v x H B u A) : 0 ≤ A := h.run.nonneg

theorem mono {m : ℕ} (h : Budget step v x H B u A) (used : m ≤ u) (price : A ≤ C) :
    Budget step v x H B m C :=
  ⟨h.run.mono le_rfl (by omega) price,fun d lt => (h.late d (by omega)).trans price⟩

theorem ofBound (late : v.deadline = true → B < u+n → 1 ≤ A)
    (ok : Bound step v x H (n+(B-(u+n))) A) :
    Budget step v x H B u A := by
  refine ⟨?_,fun d e => late d (by omega)⟩
  by_cases d : v.deadline = true
  · by_cases small : B < u+n
    · exact (Bound.late d).mono le_rfl le_rfl (late d small)
    exact ok.mono le_rfl (by omega) le_rfl
  exact ok.relax (Bool.eq_false_iff.mpr d)

theorem chain (path : Relation.RelatesInSteps (fun a b => step a = .next b) x y n)
    (h : Budget step v y H B (u+n) A) :
    Budget step v x H B u (v.pay n 0+A) :=
  ofBound (fun d e => (h.late d e).trans (le_add_of_nonneg_left (v.pay_nn ..)))
    (Bound.chain path h.run)

theorem next (e : step x = .next y) (h : Budget step v y H B (u+1) A) :
    Budget step v x H B u (v.pay 1 0+A) :=
  ofBound (fun d t => (h.late d t).trans (le_add_of_nonneg_left (v.pay_nn ..)))
    (Bound.next e h.run)

theorem halt {a : α} (e : step x = .halt a) (nn : 0 ≤ A)
    (ha : v.reward (some a) ≤ A) (late : v.deadline = true → B < u+1 → 1 ≤ A) :
    Budget step v x H B u (v.pay 1 0+A) :=
  ofBound (n := 1) (fun d t => (late d t).trans (le_add_of_nonneg_left (v.pay_nn ..)))
    ((Bound.halt e nn ha).mono le_rfl (by omega) le_rfl)

section
variable {r pc : ℕ} {p : Program r} {x y : Data r} {v : Score (Exit r)}

theorem cpu {c : CPU r} (place : Placed s p pc (.cpu c))
    (run : GenericRAM.ExecWithin s.width c x y n)
    (h : Budget (Flat.step s p) v (pc+c.size,y) H B (u+n) A) :
    Budget (Flat.step s p) v (pc,x) H B u (v.pay n 0+A) :=
  ofBound (fun d t => (h.late d t).trans (le_add_of_nonneg_left (v.pay_nn ..)))
    (Bound.cpu place run h.run)

end

section
variable {pc d q : ℕ} {p : Program 24} {x : Data 24} {v : Score (Exit 24)}

theorem uniform (h : Uniform.Input s d x) (place : Placed s p pc Uniform.sample)
    (f : Fin d → ℝ) (done : ∀ i : Fin d, Budget (Flat.step s p) v
      (pc+Uniform.sample.size,Uniform.state x d (2^s.bits) i.val) H B (u+(s.cost+10)) (f i)) :
    Budget (Flat.step s p) v (pc,x) H B u
      (mean f + v.pay (2*s.cost+13) 2 + Uniform.loss s d v) := by
  let : NeZero d := ⟨h.pos.ne'⟩
  apply ofBound _ (Uniform.apply h place f (fun i => (done i).run))
  intro hard short
  have le : 1 ≤ mean f := (mean_const (α := Fin d) 1).ge.trans
    (mean_mono fun i => (done i).late hard short)
  exact le.trans ((le_add_of_nonneg_right (v.pay_nn ..)).trans
    (le_add_of_nonneg_right (Uniform.loss_nn ..)))

theorem weighted {w : Fin d → ℝ} (h : Weighted.Input s q w x) (room : Weighted.Room s d)
    {fast : CPU 24} {work : Fin d → ℕ} (lookup : Weighted.Fast h fast work)
    (cap : ∀ i, work i+3 ≤ Weighted.retryCost d)
    (place : Placed s p pc (Weighted.sampler fast).sample)
    (f : Fin d → ℝ) (nn : ∀ i, 0 ≤ f i)
    (done : ∀ i y, Weighted.Result s x i y → Budget (Flat.step s p) v
      (pc+(Weighted.sampler fast).sample.size,y) H B (u+(s.cost+1)+(work i+5)) (f i))
    (late : v.deadline = true → ∀ i, B < u+(s.cost+1)+(work i+5) → 1 ≤ f i) :
    Budget (Flat.step s p) v (pc,x) H B u
      (h.law.payoff (fun i => v.pay (work i+5) 0 + f i) +
        (v.pay (2*s.cost+3) 2 + Weighted.loss s d * v.risk)) := by
  refine ofBound (n := s.cost+1) ?_ (Weighted.apply h room lookup cap place f nn ?_ ?_)
  · intro hard short
    have le : 1 ≤ h.law.payoff (fun i => v.pay (work i+5) 0 + f i) := by
      refine (h.law.payoff_const 1).ge.trans (Finset.sum_le_sum fun i _ => ?_)
      exact mul_le_mul_of_nonneg_left ((late hard i (by omega)).trans
        (le_add_of_nonneg_left (v.pay_nn ..))) (sub_nonneg.mpr (h.law.bin i).valid)
    exact le.trans (le_add_of_nonneg_right (add_nonneg (v.pay_nn ..)
      (mul_nonneg (by unfold Weighted.loss; positivity) v.risk_nn)))
  · intro hard i e; exact late hard i (by omega)
  · intro i y ok; exact (done i y ok).run.mono le_rfl (by omega) le_rfl

end
end Budget
end
end RAMLib.Online
