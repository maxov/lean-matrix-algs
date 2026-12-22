module
public import Algorithms.Machine.Randomness.Online.Weighted.Program
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A radix quadratic in the number of bins suffices to make a rare
linear scan cost constant on average, even for exact real weights. -/
@[expose] public section
namespace RAMLib.Online
open Cslib Flat Random
noncomputable section

theorem Locator.overhead_le {r d cost : ℕ} {s : Source}
    (wide : 6*d*(cost+3) ≤ 2^s.bits) (v : Score (Exit r)) :
    overhead s v d cost ≤ v.pay (2*s.cost+3) 2 + (d * (2/(↑(2^s.bits:ℕ):ℝ))) * v.risk := by
  let a := (d:ℝ) * (2/(↑(2^s.bits:ℕ):ℝ))
  have pos : 0 ≤ a := by unfold a; positivity
  have cap : 3*a*((cost:ℝ)+3) ≤ 1 := by
    have le : (6:ℝ)*d*(cost+3) ≤ ↑(2^s.bits:ℕ) := by exact_mod_cast wide
    unfold a
    have nz : 0 < (↑(2^s.bits:ℕ):ℝ) := by positivity
    field_simp
    linarith
  have small : 2*a ≤ 1 := by nlinarith [mul_nonneg pos (Nat.cast_nonneg (α := ℝ) cost)]
  have fee₁ := mul_le_mul_of_nonneg_right small (v.pay_nn (s.cost+1) 1)
  have fee₂ := mul_le_mul_of_nonneg_right cap v.cpu_nn
  have fee₃ := mul_nonneg pos v.cpu_nn
  unfold overhead fee
  rw [show (d:ℝ) * (4/(↑(2^s.bits:ℕ):ℝ)) = 2*a by unfold a; ring]
  change _ + _ * a ≤ _ + a * _
  unfold Score.pay at *
  push_cast at *
  linarith

namespace Weighted
variable {s : Source} {x : Data 24} {d p pc H T : ℕ} {w : Fin d → ℝ}
    {program : Program 24} {v : Score (Exit 24)}

def loss (s : Source) (d : ℕ) : ℝ := d * (2/(↑(2^s.bits:ℕ):ℝ))

structure Room (s : Source) (d : ℕ) : Prop where
  wide : 1 < 2^s.bits
  scans : 6*d*(retryCost d+3) ≤ 2^s.bits

theorem apply (h : Input s p w x) (room : Room s d) {fast : CPU 24} {work : Fin d → ℕ}
    (lookup : Fast h fast work) (cap : ∀ i, work i+3 ≤ retryCost d)
    (place : Placed s program pc (sampler fast).sample)
    (f : Fin d → ℝ) (nn : ∀ i, 0 ≤ f i)
    (short : v.deadline = true → ∀ i, T < work i+5 → 1 ≤ f i)
    (done : ∀ i y, Result s x i y → Bound (step s program) v
      (pc+(sampler fast).sample.size,y) H (T-(work i+5)) (f i)) :
    Bound (step s program) v (pc,x) H (s.cost+1+T)
      (h.law.payoff (fun i => v.pay (work i+5) 0 + f i) +
        (v.pay (2*s.cost+3) 2 + loss s d * v.risk)) := by
  have b := Locator.apply (spec h lookup cap) place room.wide nn short done
  rw [Fintype.card_fin] at b
  exact b.mono le_rfl le_rfl (add_le_add le_rfl (Locator.overhead_le room.scans v))

def code := (sampler first).sample

theorem contract (h : Input s p w x) (room : Room s d) (fit : code.size < 2^s.width) :
    Contract (step s (code.program 8)) (0,x) h.law.payoff
      (fun i a => a.1 = .inl i.val ∧ Scratch x a.2)
      (2*s.cost+7*d+27) 2 (s.cost+7*d+25) (loss s d) := by
  refine ⟨h.law.payoff_const _,fun v H f nn ok => ?_⟩
  let g := fun i => v.pay 1 0 + f i
  have done (i : Fin d) (y : Data 24) (res : Result s x i y) :
      Bound (step s (code.program 8)) v (0+code.size,y) H (7*d+24-(7*d+18+5)) (g i) := by
    rw [zero_add,show 7*d+24-(7*d+18+5) = 1 by omega]
    have wide := h.fit
    exact Bound.halt (code.halt 8 (x := y) fit (by
      rw [res.idx]
      change decide (i.val < 2^s.width) = true
      exact decide_eq_true (by omega))) (nn i) (ok i _ ⟨res.idx,res.frame⟩)
  have b := apply (v := v) (T := 7*d+24) (work := fun _ => 7*d+18)
    h room (first_spec h) (by intro; unfold retryCost; omega) (.top code 8 fit) g
    (fun i => add_nonneg (v.pay_nn ..) (nn i)) (by intros; omega) done
  refine b.mono le_rfl (by omega) ?_
  have plus (b : ℝ) (u : Fin d → ℝ) : h.law.payoff (fun i => b + u i) = b + h.law.payoff u := by
    simp only [Partition.payoff,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h.law.total,one_mul]
  unfold g
  rw [plus,plus]
  unfold Score.pay
  push_cast
  exact le_of_eq (by ring)

theorem weights (h : Input s p w x) (i : Fin d) :
    h.law.payoff (fun j => if j = i then 1 else 0) = w i / ∑ j, w j := by
  simp [Partition.payoff,Input.law,weighted_width]

open Filter Topology

theorem probability (h : Input s p w x) (room : Room s d) (fit : code.size < 2^s.width) (i : Fin d) :
    Tendsto (fun t => (run (step s (code.program 8)) t (0,x)).expectReal
      (observed fun a => if a.1 = .inl i.val then 1 else 0)) atTop (𝓝 (w i / ∑ j, w j)) := by
  rw [← weights h i]
  refine (contract h room fit).exact_law _ _ ?_ ?_ ?_ ?_
  · intro j; split <;> norm_num
  · intro j; split <;> norm_num
  · simp only [Partition.payoff,mul_sub,mul_one,Finset.sum_sub_distrib,h.law.total]
  · intro j a ha; simp [ha.1,Fin.ext_iff]

end Weighted
end
end RAMLib.Online
