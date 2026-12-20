import RealRAM.SampleDraw
import Mathlib.Tactic.FieldSimp

namespace RealRAM.Random.Sample
open Finset RandomCode
noncomputable section

def status : Program :=
  .branch accepted (setReg 5 (.lit 1)) (setReg 5 (.lit 0))
def sampler := rawSampler.seq (.embed status)
def decode (s : Memory) := if s.nat 5 0 = 1 then some (s.nat 3 0) else none

def reject (n : ℕ) : ℝ := 1 - n / (2:ℝ)^width n

theorem reject_range (n : ℕ) (hn : 0 < n) : 0 ≤ reject n ∧ reject n ≤ 1/2 := by
  have p : (0:ℝ) < 2^width n := by positivity
  obtain ⟨h,g⟩ := size n hn
  have h' : (n:ℝ) ≤ 2^width n := by exact_mod_cast h
  have g' : (2:ℝ)^width n < 2*n := by exact_mod_cast g
  unfold reject
  constructor
  · exact sub_nonneg.mpr ((div_le_one p).mpr h')
  have : (1:ℝ)/2 ≤ n / (2:ℝ)^width n := (le_div_iff₀ p).mpr (by linarith)
  linarith

def stopCost (j : ℕ) : ℝ := if j = 0 then 0 else 6

/-- A payoff on the decoded result plus linear charges on the actual bits
and steps. Exhausted fuel incurs no further stop test. -/
def mean (n : ℕ) (f : Option ℕ → ℝ) (bits time : ℝ) : ℕ → ℝ
  | 0 => f none
  | j+1 => bits * width n + time * (8 + (expense n : ℝ)) +
    ((∑ z ∈ range n, f (some z)) + n * (time * stopCost j)) / 2^width n +
    reject n * mean n f bits time j

variable {n k : ℕ} {s : Memory}

theorem average (hn : 0 < n) (f : ℕ → ℝ) (a b c : ℝ) :
    (∑ z ∈ range (2^width n), (a + if z < n then f z + b else c)) / 2^width n =
    a + ((∑ z ∈ range n, f z) + n*b) / 2^width n + reject n*c := by
  have le := (size n hn).1
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have splitSum : (∑ z ∈ range (2^width n), if z < n then f z + b else c) =
      (∑ z ∈ range n, f z) + n*b + ((2:ℝ)^width n - n)*c := by
    conv_lhs => rw [← Nat.add_sub_of_le le,sum_range_add]
    rw [sum_congr (s₂ := range n) (g := fun z => f z + b) rfl
      (fun z h => ite_eq_left (mem_range.mp h)),sum_add_distrib]
    simp [Nat.cast_sub le]
  rw [splitSum,reject]
  field_simp
  ring

theorem attempts_mean (hn : 0 < n) (f : Option ℕ → ℝ) (bits time : ℝ) (j : ℕ)
    (s : Memory) (h : Ready n k s) (pay : Outcome → ℕ → ℝ)
    (spec : ∀ a i, pay a i =
      f (if a.value.nat 3 0 < a.value.nat 0 0 then some (a.value.nat 3 0) else none) +
        bits*i + time*a.usage.steps) :
    (attempts j s).expect pay =
      if s.nat 3 0 < n then f (some (s.nat 3 0)) + time * stopCost j else mean n f bits time j := by
  induction j generalizing s pay with
  | zero =>
    change pay ⟨s,0,0⟩ 0 = _
    rw [spec _ _,h.size]
    split <;> simp [mean,stopCost]
  | succ j ih =>
    unfold attempts
    rw [repeatUntil]
    have test : (accepted.eval emptyEnv s).value = decide (s.nat 3 0 < n) := by
      change decide (s.nat 3 0 < s.nat 0 0) = _
      rw [h.size]
    simp only [test,decide_eq_true_eq]
    split
    · rw [Tree.expect,spec _ _,h.size]
      simp_all [stopCost,Usage.append,Test.eval,accepted,Test.cost,reg,NatExpr.cost]
    rw [charge_pay,chain,Tree.expectation_bind]
    rw [attempt_pay h _ (fun z => bits * width n + time * (8 + (expense n : ℝ)) +
      if z < n then f (some z) + time * stopCost j else mean n f bits time j) ?_]
    · exact average hn _ _ _ _
    intro a ha ht
    simp only [charge_pay]
    let g : Outcome → ℕ → ℝ := fun r i =>
      f (if r.value.nat 3 0 < r.value.nat 0 0 then some (r.value.nat 3 0) else none) +
        bits*i + time*r.usage.steps
    have rest := ih a.value ha g (fun _ _ => rfl)
    rw [← rest,← (attempts j a.value).const (bits * width n + time * (8 + (expense n : ℝ))),
      ← one_mul ((attempts j a.value).expect g),← Tree.linear]
    apply le_antisymm <;> apply Tree.mono_on <;> intro r i hr
    all_goals
      rw [spec]
      simp only [g,Usage.append,Test.eval,accepted,Test.cost,reg,NatExpr.cost,ht,Nat.cast_add,
        Nat.cast_ofNat,one_mul]
      exact le_of_eq (by ring)

end
end RealRAM.Random.Sample
