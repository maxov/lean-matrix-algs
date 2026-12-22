module
public import Algorithms.Machine.Randomness.Online.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Forward resource accounting inside a backward proof. The caller
allocates time and a number of sampling calls along each ideal path.
Each call allows two expected source digits and a common deadline penalty.
A continuation carries the total path price, including charges so far. -/
@[expose] public section
namespace RAMLib.Online
open Cslib Flat Random
noncomputable section
variable {σ α : Type} {s : Source} {step : σ → Action s σ α} {x y : σ}
    {v : Score α} {H B u n q : ℕ} {A C δ : ℝ}

def Score.bill (v : Score α) (δ : ℝ) (u q : ℕ) := v.pay u (2*q) + q*δ*v.risk

def Tally (step : σ → Action s σ α) (v : Score α) (x : σ)
    (H B : ℕ) (δ : ℝ) (u q : ℕ) (price : ℝ) :=
  Budget step v x H B u (price - v.bill δ u q)

namespace Tally

theorem increase {i j : ℕ} (h : Tally step v x H B δ u q A)
    (nn : 0 ≤ δ) (time : i ≤ u) (calls : j ≤ q) (price : A ≤ C) :
    Tally step v x H B δ i j C := by
  apply Budget.mono h time
  exact sub_le_sub price (add_le_add (v.pay_mono time (by omega))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr calls) nn) v.risk_nn))

theorem mono (h : Tally step v x H B δ u q A)
    (time : n ≤ u) (price : A ≤ C) : Tally step v x H B δ n q C :=
  Budget.mono h time (sub_le_sub price (add_le_add (v.pay_mono time le_rfl) le_rfl))

theorem chain (path : Relation.RelatesInSteps (fun a b => step a = .next b) x y n)
    (h : Tally step v y H B δ (u+n) q A) :
    Tally step v x H B δ u q A := by
  refine (Budget.chain path h).mono le_rfl ?_
  unfold Score.bill Score.pay
  push_cast
  exact le_of_eq (by ring)

theorem next (e : step x = .next y) (h : Tally step v y H B δ (u+1) q A) :
    Tally step v x H B δ u q A := by
  refine (Budget.next e h).mono le_rfl ?_
  unfold Score.bill Score.pay
  push_cast
  exact le_of_eq (by ring)

theorem halt {a : α} (e : step x = .halt a) (nn : 0 ≤ C)
    (ha : v.reward (some a) ≤ C) (late : v.deadline = true → B < u+1 → 1 ≤ C) :
    Tally step v x H B δ u q (C + v.bill δ (u+1) q) := by
  refine (Budget.halt e nn ha late).mono le_rfl ?_
  unfold Score.bill Score.pay
  push_cast
  exact le_of_eq (by ring)

section
variable {r pc : ℕ} {p : Program r} {x y : Data r} {v : Score (Exit r)}

theorem cpu {c : CPU r} (place : Placed s p pc (.cpu c))
    (run : GenericRAM.ExecWithin s.width c x y n)
    (h : Tally (Flat.step s p) v (pc+c.size,y) H B δ (u+n) q A) :
    Tally (Flat.step s p) v (pc,x) H B δ u q A := by
  refine (Budget.cpu place run h).mono le_rfl ?_
  unfold Score.bill Score.pay
  push_cast
  exact le_of_eq (by ring)

end

section
variable {pc d b : ℕ} {p : Program 24} {x : Data 24} {v : Score (Exit 24)}

def unitTime (s : Source) := 2*s.cost+13

theorem uniform (h : Uniform.Input s d x) (place : Placed s p pc Uniform.sample)
    (loss : d/(↑(2^s.bits:ℕ):ℝ) ≤ δ) (f : Fin d → ℝ)
    (done : ∀ i : Fin d, Tally (Flat.step s p) v
      (pc+Uniform.sample.size,Uniform.state x d (2^s.bits) i.val)
      H B δ (u+unitTime s) (q+1) (f i)) :
    Tally (Flat.step s p) v (pc,x) H B δ u q (mean f) := by
  let : NeZero d := ⟨h.pos.ne'⟩
  let k := v.bill δ (u+unitTime s) (q+1)
  have move := Budget.uniform (v := v) (u := u) (B := B) (H := H) h place (fun i => f i + -k)
    (fun i => Budget.mono (done i) (by unfold unitTime; omega) (by rw [sub_eq_add_neg]))
  refine move.mono le_rfl ?_
  rw [mean_add,mean_const]
  have le := mul_le_mul_of_nonneg_right loss v.risk_nn
  unfold k Uniform.loss Score.bill Score.pay unitTime
  push_cast at le ⊢
  linarith

private theorem possible (s : Source) (x : Data 24) (i : Fin d) :
    ∃ y, Weighted.Result s x i y := by
  let y := ((x.set 8 (.inl i.val)).set 12 (.inr 0)).set 13 (.inr 0)
  refine ⟨y,⟨?_,fun _ _ => rfl⟩,rfl,?_⟩
  · intro j hj
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hj
    simp [y,GenericRAM.Data.set,hj.1,hj.2.2.2.2.1,hj.2.2.2.2.2.1]
  · exact (RAMLib.Algebraic.lt_eval (s := y) (a := 12) (b := 13) (x := (0:ℝ)) (y := 0)
      s.width rfl rfl).trans (by simp)

theorem weighted {w : Fin d → ℝ} (h : Weighted.Input s b w x) (room : Weighted.Room s d)
    {fast : CPU 24} {work : Fin d → ℕ} (lookup : Weighted.Fast h fast work)
    (cap : ∀ i, work i+3 ≤ Weighted.retryCost d)
    (place : Placed s p pc (Weighted.sampler fast).sample)
    (loss : Weighted.loss s d ≤ δ) (f : Fin d → ℝ)
    (done : ∀ i y, Weighted.Result s x i y → Tally (Flat.step s p) v
      (pc+(Weighted.sampler fast).sample.size,y) H B δ (u+(work i+unitTime s)) (q+1) (f i)) :
    Tally (Flat.step s p) v (pc,x) H B δ u q (h.law.payoff f) := by
  let g (i : Fin d) := f i - v.bill δ (u+(work i+unitTime s)) (q+1)
  have cont (i y) (ok : Weighted.Result s x i y) : Budget (Flat.step s p) v
      (pc+(Weighted.sampler fast).sample.size,y) H B (u+(s.cost+1)+(work i+5)) (g i) :=
    Budget.mono (done i y ok) (by unfold unitTime; omega) le_rfl
  have ok (i) := cont i _ (possible s x i).choose_spec
  have move := Budget.weighted h room lookup cap place g (fun i => (ok i).nonneg) cont
    (fun d i => (ok i).late d)
  refine move.mono le_rfl ?_
  let c := v.bill δ u q + (v.pay (2*s.cost+3) 2 + Weighted.loss s d*v.risk)
  have le : h.law.payoff (fun i => v.pay (work i+5) 0 + g i) ≤
      h.law.payoff (fun i => f i - c) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (h.law.bin i).valid)
    have le := mul_le_mul_of_nonneg_right loss v.risk_nn
    unfold c g Score.bill Score.pay unitTime
    push_cast
    linarith [v.cpu_nn]
  have eq : h.law.payoff (fun i => f i - c) = h.law.payoff f - c := by
    simp only [Partition.payoff,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.law.total,one_mul]
  rw [eq] at le
  unfold c at le
  linarith

end
end Tally
end
end RAMLib.Online
