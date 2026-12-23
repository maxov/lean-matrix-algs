/- Bound the probability of any oversized solver input across all calls. -/
import Applications.Cut.Uniform.Complexity.Theory.Budget
import Applications.Cut.Uniform.Analysis.Theory.Cauchy.Law
import Applications.Cut.Uniform.Trials.Theory.TapeRisk

noncomputable section
namespace UniformCut.Work
open MeasureTheory Observed RealCut
variable {V E : Type}

theorem card_eq_length [Fintype E] (xs : List E) (nd : xs.Nodup) (all : ∀ e, e ∈ xs) :
    Fintype.card E = xs.length := by
  classical
  have eq : xs.toFinset = Finset.univ := by ext; simp [all]
  rw [← List.toFinset_card_of_nodup nd,eq,Finset.card_univ]

theorem bits_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ bits n := by
  have h := width n
  by_contra! small
  have := Nat.pow_le_pow_right (n:=2) (by decide) (show bits n ≤ 1 by omega)
  omega

theorem ample {n P d c L : ℕ} (hn : 2 ≤ n) (size : P ≤ (2^bits n)^d)
    (bound : L ≤ 5*P^3) : 4 * L * n^c ≤ 2^precision n d c := by
  let b := bits n
  have two : 2 ≤ b := bits_two hn
  calc
    _ ≤ 4*(5*((2^b)^d)^3)*((2^b)^c) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (bound.trans
        (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left size 3)))) (Nat.pow_le_pow_left (width n).le c)
    _ ≤ 2^5 * (((2^b)^d)^3 * ((2^b)^c)) := by
      convert Nat.mul_le_mul_right (((2^b)^d)^3 * ((2^b)^c)) (by decide : 4*5 ≤ (2:ℕ)^5)
        using 1
      ring
    _ = 2^(5 + b*d*3 + b*c) := by rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]; ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change 5 + b*d*3 + b*c ≤ (3*d+c+4)*b
      nlinarith

def cap (r : ℕ) : ℝ := (2:ℝ)^(5*r)

def Huge (V : Type) (L r : ℕ) (x : ℕ → Draw V) : Prop :=
  ∃ k, k < L ∧ Oversized (batch V r) (cap r) (x k)

theorem size_per_call {n r : ℕ} (b : bits n ≤ r) (hr : 7 ≤ r) :
    (n:ℝ) * (1 + ((72*r:ℕ):ℝ)) / cap r ≤ share r := by
  have size : 1 + 72*r ≤ 2^(2*r) := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (n:=2) (by decide) hr)
      (Nat.lt_two_pow_self (n:=r)).le
    rw [two_mul,pow_add]
    omega
  have nn := (width n).le.trans (Nat.pow_le_pow_right (by decide) b)
  rw [cap,share,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show n*(1+72*r)*2^r ≤ 2^(5*r) from calc
    _ ≤ 2^r*2^(2*r)*2^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul nn size)
    _ = 2^(r+2*r+r) := by rw [pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega))

theorem oversized_tape [Fintype V] {n r L : ℕ} (eq : Fintype.card V = n)
    (b : bits n ≤ r) (hr : 7 ≤ r) :
    (tapeLaw (drawLaw V Cauchy.law)).real {z | Huge V L r z} ≤ L * share r := by
  let ν := drawLaw V Cauchy.law
  let p := batch V r
  have law : Sampling p ν := sampling Cauchy.standard _ _ _ _
  have high := oversized law (show 1 ≤ cap r from one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))
  rw [eq] at high
  have count : p.js.length = 72*r := List.length_range
  rw [count] at high
  let bad := fun k => {z : ℕ → Draw V | Oversized p (cap r) (z k)}
  refine union_bound L bad _ ?_ _ ?_
  · intro k _
    have ev : MeasurePreserving (fun z => z k) (tapeLaw ν) ν :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k
    have pre := Measure.le_map_apply (μ:=tapeLaw ν) ev.measurable.aemeasurable {d | Oversized p (cap r) d}
    rw [ev.map_eq] at pre
    exact (ENNReal.toReal_mono (measure_ne_top ν _) pre).trans
      (high.trans (size_per_call b hr))
  · rintro z good ⟨k,hk,bad'⟩
    exact good k hk bad'
end UniformCut.Work
