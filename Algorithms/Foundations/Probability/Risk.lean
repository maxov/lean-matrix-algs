module

public import Algorithms.Foundations.Probability.Decay

/-! Conditional union bounds on finite tapes. Only a successful prefix
must justify the next step. Siblings may share the very same suffix. -/
@[expose] public section
noncomputable section
namespace SC
open Classical
variable {Ω Ω₂ : Type} [Fintype Ω] [Fintype Ω₂] {P Q R : Ω → Prop}

export RAMLib.Random (miss)
def risk (P : Ω → Prop) := av (fun a => miss (P a))

theorem risk_mono (imp : ∀ a, P a → Q a) : risk Q ≤ risk P :=
  av_mono fun a => by unfold miss; split_ifs <;> grind

theorem risk_zero (h : ∀ a, P a) : risk P = 0 := by simp [risk,miss,h,av,RAMLib.Random.mean]

theorem risk_join (h : ∀ a, P a → Q a → R a) : risk R ≤ risk P + risk Q := by
  unfold risk
  rw [← av_add]
  apply av_mono
  intro a
  unfold miss
  split_ifs <;> grind

theorem risk_then [Nonempty Ω] [Nonempty Ω₂] {p q : ℝ}
    (first : risk P ≤ p) (out : Ω → Ω₂ → Prop)
    (hq : 0 ≤ q) (next : ∀ a, P a → risk (out a) ≤ q) :
    av (fun a => risk (out a)) ≤ p + q := by
  have each (a) : risk (out a) ≤ miss (P a) + q := by
    by_cases h : P a
    · simpa [miss,h] using next a h
    have ub : risk (out a) ≤ av (fun _ : Ω₂ => (1:ℝ)) :=
      av_mono fun e => by unfold miss; split <;> norm_num
    simpa [miss,h,av_const] using ub.trans (show av (fun _ : Ω₂ => (1:ℝ)) ≤ 1 + q by
      rw [av_const]; linarith)
  apply (av_mono each).trans
  rw [av_add,av_const]
  exact add_le_add_left first _

theorem risk_cons [Nonempty Ω] {n : ℕ} {p q : ℝ}
    (first : risk P ≤ p) (out : (Fin (n+1) → Ω) → Prop)
    (hq : 0 ≤ q) (next : ∀ a, P a → risk (fun t => out (Fin.cons a t)) ≤ q) :
    risk out ≤ p + q := by
  rw [risk,av_cons]
  exact risk_then first (fun a t => out (Fin.cons a t)) hq next

theorem risk_exists [Nonempty Ω] (h : risk P < 1) : ∃ a, P a := by
  by_contra! z
  simp [risk,miss,z] at h

variable {S : Type}

omit [Fintype Ω] in
/-- Test a predicate on the actual state and draw before each transition. -/
def During (step : S → Ω → S) (check : S → Ω → Prop) :
    (n : ℕ) → S → (Fin n → Ω) → Prop
  | 0,_,_ => True
  | n+1,s,t => check s (t 0) ∧ During step check n (step s (t 0)) (Fin.tail t)

/-- Keep the intermediate guarantees as well as the final invariant. -/
theorem risk_during [Nonempty Ω] {I : S → Prop} {step : S → Ω → S} {check : S → Ω → Prop}
    {p : ℝ} (hp : 0 ≤ p)
    (next : ∀ s, I s → risk (fun a => check s a ∧ I (step s a)) ≤ p)
    (n : ℕ) {s : S} (h : I s) :
    risk (fun t => During step check n s t ∧ I (play step n s t)) ≤ n*p := by
  induction n generalizing s with
  | zero =>
    rw [risk_zero (P := fun t => During step check 0 s t ∧ I (play step 0 s t))
      (fun _ => ⟨trivial,h⟩)]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ p]
    refine risk_cons (next s h)
      (fun t => During step check (n+1) s t ∧ I (play step (n+1) s t)) (by positivity) ?_
    intro a ok
    simpa only [During,play,Fin.cons_zero,Fin.tail_cons,ok.1,true_and] using ih ok.2

/-- Iterate an invariant which holds except with conditional risk p. -/
theorem risk_play [Nonempty Ω] {I : S → Prop} {step : S → Ω → S}
    {p : ℝ} (hp : 0 ≤ p) (next : ∀ s, I s → risk (fun a => I (step s a)) ≤ p)
    (n : ℕ) {s : S} (h : I s) :
    risk (fun t => I (play step n s t)) ≤ n*p := by
  have bound := risk_during (step := step) (check := fun _ _ => True) (I := I) hp
    (by simpa only [true_and] using next) n h
  exact (risk_mono fun _ z => z.2).trans bound

end SC
