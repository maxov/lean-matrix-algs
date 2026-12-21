module

public import CslibFrontier.Languages.Probabilistic.Expect
import Mathlib.Tactic.NormNum

/-! Conditional error bounds for Frontier computations. Outcomes may include
the entire transcript, elapsed work and number of consumed bits. -/

@[expose] public section

namespace RAMLib.Random
open Cslib Classical
open scoped ENNReal

variable {α β : Type} {p q : ℝ≥0∞}

/-- Only successful prefixes need a guarantee for the continuation. -/
theorem conditional_union (m : ProbComp α) (next : α → ProbComp β)
    (bad : α → Prop) (err : α → β → Prop)
    (first : m.expect (fun a => if bad a then 1 else 0) ≤ p)
    (second : ∀ a ∈ m.support, ¬bad a →
      (next a).expect (fun b => if err a b then 1 else 0) ≤ q) :
    ProbComp.expect (m >>= fun a => (fun b => (a,b)) <$> next a)
      (fun r => if bad r.1 ∨ err r.1 r.2 then 1 else 0) ≤ p + q := by
  rw [ProbComp.expect_bind]
  refine le_trans ?_ (add_le_add first (le_refl q))
  rw [← ProbComp.expect_add_const]
  apply ProbComp.expect_mono_on_support
  intro a ha
  rw [ProbComp.expect_map]
  by_cases e : bad a
  · simp [e]
  · simpa only [e,false_or,ite_false,zero_add] using second a ha e

/-- The flag can be cleared on success, with a cost-free identity step
afterwards. Each still-active step may depend on the full previous history. -/
theorem amplify (step : α → ProbComp α) (active : α → Prop) (start : α) (k : ℕ)
    (cond : ∀ i < k, ∀ a ∈ (OracleComp.iterate i step start).support,
      (step a).expect (fun b => if active b then 1 else 0) ≤ if active a then p else 0) :
    ProbComp.expect (OracleComp.iterate k step start)
      (fun b => if active b then 1 else 0) ≤ p^k := by
  induction k with
  | zero => simp; split <;> simp
  | succ k ih =>
    rw [OracleComp.iterate_succ, ProbComp.expect_bind,pow_succ']
    refine le_trans ?_ (mul_le_mul_right (ih (fun i hi => cond i (by omega))) p)
    rw [← ProbComp.expect_mul_left]
    apply ProbComp.expect_mono_on_support
    intro a ha
    simpa only [mul_ite,mul_one,mul_zero] using cond k (by omega) a ha

theorem joint (m : ProbComp α) (good : α → Prop) (time : α → ℕ) (limit : ℕ)
    (success : p ≤ m.expect (fun x => if good x then 1 else 0))
    (tail : m.expect (fun x => if limit < time x then 1 else 0) ≤ q) :
    p - q ≤ m.expect (fun x => if good x ∧ time x ≤ limit then 1 else 0) := by
  apply tsub_le_iff_right.mpr
  refine success.trans (le_trans ?_ (add_le_add le_rfl tail))
  rw [← ProbComp.expect_add]
  apply ProbComp.expect_mono
  intro x
  split_ifs <;> simp_all

theorem reuse_counterexample :
    (1/2 : ℝ≥0∞)^2 < ProbComp.expect (ProbComp.uniform Bool)
      (fun b => if b = true ∧ b = true then 1 else 0) := by
  rw [ProbComp.expect_uniform]
  simp
  rw [← ENNReal.inv_pow, ENNReal.inv_lt_inv]
  norm_num

end RAMLib.Random
