import RealRAM.SampleLaw

namespace RealRAM.Random.Sample
open Finset RandomCode
noncomputable section

theorem status_spec (s : Memory) :
    decode (run status emptyEnv s).value =
      (if s.nat 3 0 < s.nat 0 0 then some (s.nat 3 0) else none) ∧
    (run status emptyEnv s).usage.steps = 9 := by
  simp [status,accepted,run,Test.eval,Test.read,Test.cost,reg,setReg,NatExpr.read,
    NatExpr.cost,NatExpr.eval,Usage.append,decode]
  split <;> simp [Memory.writeNat]

theorem expectation (n k : ℕ) (hn : 0 < n) (s : Memory)
    (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) (f : Option ℕ → ℝ) (bits time : ℝ) :
    (sampler.law s).expect (fun a i => f (decode a.value) + bits*i + time*a.usage.steps) =
      time*(33+22*width n) + mean n f bits time k := by
  let t := run setup emptyEnv s
  obtain ⟨ht,init,c,_⟩ := prepared n k hn s hs hk
  rw [sampler,RandomCode.bind,rawSampler,RandomCode.bind,law,Tree.expect,law,charge_pay]
  simp only [NatExpr.eval,NatExpr.read,ht.attempts,law,Tree.expect,zero_add,add_zero]
  let g : Outcome → ℕ → ℝ := fun a i =>
    f (if a.value.nat 3 0 < a.value.nat 0 0 then some (a.value.nat 3 0) else none) +
      bits*i + time*a.usage.steps
  have rest := attempts_mean hn f bits time k t.value ht g (fun _ _ => rfl)
  change t.value.nat 3 0 = n at init
  rw [init,ite_eq_right (lt_irrefl _)] at rest
  rw [← rest,← (attempts k t.value).const (time*(33+22*width n)),
    ← one_mul ((attempts k t.value).expect g),← Tree.linear]
  apply le_antisymm <;> apply Tree.mono_on <;> intro a i _
  all_goals
    simp only [g,Usage.append,c,(status_spec a.value).1,(status_spec a.value).2,
      NatExpr.cost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,one_mul]
    exact le_of_eq (by ring)

variable {n k : ℕ} {s : Memory}

def mass (s : Memory) (y : Option ℕ) :=
  (sampler.law s).expect (fun a _ => if decode a.value = y then 1 else 0)

theorem point (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) (y : Option ℕ) :
    mass s y = mean n (fun a => if a = y then 1 else 0) 0 0 k := by
  simpa [mass] using expectation n k hn s hs hk (fun a => if a = y then 1 else 0) 0 0

theorem failure (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) :
    mass s none = reject n ^ k := by
  rw [point hn hs hk]
  clear hk
  induction k with
  | zero => simp [mean]
  | succ k ih => simp [mean,ih,pow_succ']

theorem failure_bound (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) :
    mass s none ≤ (1/2)^k := by
  rw [failure hn hs hk]
  exact pow_le_pow_left₀ (reject_range n hn).1 (reject_range n hn).2 k

theorem successful (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k)
    (i : ℕ) (hi : i < n) :
    mass s (some i) = (1 - reject n ^ k) / n := by
  rw [point hn hs hk]
  clear hk
  have nz : (n:ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [mean]
  | succ k ih =>
    rw [mean,ih,pow_succ']
    simp [hi]
    unfold reject
    field_simp
    ring

theorem conditional (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k)
    (i : ℕ) (hi : i < n) (pos : 0 < 1 - mass s none) :
    mass s (some i) / (1 - mass s none) = 1 / n := by
  rw [successful hn hs hk i hi,← failure hn hs hk]
  field_simp

theorem expectedBits (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) :
    (sampler.law s).expect (fun _ i => i) ≤ 2 * (width n : ℝ) := by
  have eq := expectation n k hn s hs hk (fun _ => 0) 1 0
  simp only [zero_mul,add_zero,zero_add,one_mul] at eq
  rw [eq]
  clear hk eq
  induction k with
  | zero => simp [mean]
  | succ k ih =>
    rw [mean]
    have h := mul_le_mul_of_nonneg_left ih (reject_range n hn).1
    have g := mul_le_mul_of_nonneg_right (reject_range n hn).2
      (show 0 ≤ 2 * (width n : ℝ) by positivity)
    simp only [one_mul,zero_mul,sum_const_zero,mul_zero,add_zero,zero_div]
    linarith

theorem expectedTime (hn : 0 < n) (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) :
    (sampler.law s).expect (fun a _ => a.usage.steps) ≤ 73 + 58 * (width n : ℝ) := by
  have eq := expectation n k hn s hs hk (fun _ => 0) 0 1
  simp only [zero_mul,zero_add,one_mul] at eq
  rw [eq]
  suffices mean n (fun _ => 0) 0 1 k ≤ 40 + 36 * (width n : ℝ) by linarith
  clear hk eq
  induction k with
  | zero => simp [mean]; positivity
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih (reject_range n hn).1
    have g := mul_le_mul_of_nonneg_right (reject_range n hn).2
      (show 0 ≤ 40 + 36 * (width n : ℝ) by positivity)
    have ratio : n * stopCost k / (2:ℝ)^width n ≤ 6 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^width n)).mpr
      have bound : (n:ℝ) ≤ 2^width n := by exact_mod_cast (size n hn).1
      unfold stopCost
      split <;> linarith
    rw [mean]
    simp only [zero_mul,zero_add,one_mul,sum_const_zero,expense,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith

end
end RealRAM.Random.Sample
