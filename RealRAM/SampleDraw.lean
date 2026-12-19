import RealRAM.SampleSetup

namespace RealRAM.Random.Sample
open Finset RandomCode
noncomputable section

def never : Test 0 := .lt (.lit 0) (.lit 0)
def digit : RandomCode false := .seq (.bit 4 (.lit 0))
  (.embed (setReg 3 (.add (.mul (reg 3) (.lit 2)) (reg 4))))
def digits := repeatUntil (never.eval emptyEnv) digit.law
def attempt : RandomCode false :=
  .seq (.embed (setReg 3 (.lit 0))) (.loop (reg 1) never digit)
def accepted : Test 0 := .lt (reg 3) (reg 0)
def attempts := repeatUntil (accepted.eval emptyEnv) attempt.law
def rawSampler : RandomCode false :=
  .seq (.embed setup) (.loop (.load 0 (.lit 1)) accepted attempt)

def pushDigit (s : Memory) (b : ℕ) := (s.writeNat 4 0 b).writeNat 3 0 (s.nat 3 0 * 2 + b)

variable {n k : ℕ} {s : Memory}

theorem Ready.push (h : Ready n k s) (b : ℕ) : Ready n k (pushDigit s b) := by
  constructor <;> simp [pushDigit,Memory.writeNat,h.size,h.bits,h.attempts,h.power]

theorem charge_pay (u : Usage) (t : Law) (f : Outcome → ℕ → ℝ) :
    (charge u t).expect f = t.expect (fun a i => f ⟨a.value,u.append a.usage⟩ i) := by
  simp only [charge,Tree.expectation_bind,Tree.expect,add_zero]

def paid (u : Usage) (f : Outcome → ℕ → ℝ) (a : Outcome) (i : ℕ) :=
  f ⟨a.value,u.append a.usage⟩ (i+1)

theorem digit_pay (s : Memory) (j : ℕ) (f : Outcome → ℕ → ℝ) :
    (digits (j+1) s).expect f =
    let fee := Usage.mk 18 (max 4 (s.nat 3 0 * 2))
    ((digits j (pushDigit s 0)).expect (paid fee f) +
      (digits j (pushDigit s 1)).expect (paid ⟨18,max 4 (s.nat 3 0 * 2 + 1)⟩ f)) / 2 := by
  unfold digits
  rw [repeatUntil]
  simp [never,Test.eval,Test.read,NatExpr.read,Test.cost,NatExpr.cost,Test.peak,NatExpr.peak,
    chain,Tree.expectation_bind,digit,law,Tree.bind,Tree.expect,charge,
    setReg,reg,run,NatExpr.eval,Usage.append,Memory.writeNat,pushDigit,
    max_assoc,max_left_comm,max_comm]
  all_goals congr 5 <;> ext <;> simp only [paid,Usage.append] <;> congr 3 <;> omega

theorem digits_pay (j : ℕ) (s : Memory) (h : Ready n k s)
    (f : Outcome → ℕ → ℝ) (g : ℕ → ℝ)
    (pay : ∀ a : Outcome, Ready n k a.value → a.usage.steps = 18*j →
      f a j = g (a.value.nat 3 0)) :
    (digits j s).expect f =
      (∑ z ∈ range (2^j), g (s.nat 3 0 * 2^j + z)) / 2^j := by
  induction j generalizing s f with
  | zero =>
    change f ⟨s,0,0⟩ 0 = _
    rw [pay _ h rfl]
    simp
  | succ j ih =>
    rw [digit_pay]
    dsimp only
    rw [ih _ (h.push 0) _ (by
      intro a ha ht
      unfold paid; refine pay ⟨_,_⟩ ha ?_
      simp only [Usage.append,ht]; omega),
        ih _ (h.push 1) _ (by
      intro a ha ht
      unfold paid; refine pay ⟨_,_⟩ ha ?_
      simp only [Usage.append,ht]; omega)]
    have val (b : ℕ) : (pushDigit s b).nat 3 0 = s.nat 3 0 * 2 + b := by
      simp [pushDigit,Memory.writeNat]
    rw [val,val,pow_succ,pow_succ,show 2^j * 2 = (2^j + 2^j : ℕ) by omega,
      sum_range_add]
    simp only [mul_add,add_mul,one_mul,add_zero]
    have eq : s.nat 3 0 * 2 * 2^j = s.nat 3 0 * 2^j + s.nat 3 0 * 2^j := by ring
    simp only [eq,add_assoc]
    ring

def expense (n : ℕ) := 6 + 18 * width n

theorem attempt_pay (h : Ready n k s) (f : Outcome → ℕ → ℝ) (g : ℕ → ℝ)
    (pay : ∀ a : Outcome, Ready n k a.value → a.usage.steps = expense n →
      f a (width n) = g (a.value.nat 3 0)) :
    (attempt.law s).expect f = (∑ z ∈ range (2^width n), g z) / 2^width n := by
  let t := s.writeNat 3 0 0
  have ht : Ready n k t := by
    constructor <;> simp [t,Memory.writeNat,h.size,h.bits,h.attempts,h.power]
  rw [attempt,RandomCode.bind,law,Tree.expect,law,charge_pay]
  simp only [zero_add]
  change (digits (t.nat 1 0) t).expect _ = _
  rw [ht.bits,digits_pay _ _ ht _ g (by
    intro a ha htm
    refine pay ⟨_,_⟩ ha ?_
    change 3 + (3 + a.usage.steps) = expense n
    unfold expense
    omega)]
  simp [t,Memory.writeNat]

end
end RealRAM.Random.Sample
