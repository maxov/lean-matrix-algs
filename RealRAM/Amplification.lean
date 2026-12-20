import RealRAM.RandomCode

namespace RealRAM.Random.Tree
noncomputable section
open Classical
variable {α : Type}

/-- Membership includes the depth. This lets a history carry elapsed
time, an adaptive next request or the entire previous transcript. -/
inductive Reaches : Tree α → α → ℕ → Prop where
  | here (x : α) : Reaches (.leaf x) x 0
  | left {l r : Tree α} {x i} : Reaches l x i → Reaches (.fork l r) x (i+1)
  | right {l r : Tree α} {x i} : Reaches r x i → Reaches (.fork l r) x (i+1)

theorem mono_on (t : Tree α) {f g : α → ℕ → ℝ}
    (h : ∀ x i, t.Reaches x i → f x i ≤ g x i) : t.expect f ≤ t.expect g := by
  induction t generalizing f g with
  | leaf x => exact h _ _ (.here x)
  | fork l r hl hr =>
    rw [expect,expect]
    exact div_le_div_of_nonneg_right (add_le_add (hl (fun x i hi => h x (i+1) (.left hi)))
      (hr (fun x i hi => h x (i+1) (.right hi)))) (by norm_num)

theorem walk_reaches (t : Tree α) (ω : Tape) (i : ℕ) :
    t.Reaches (t.walk ω i).1 (t.walk ω i).2 := by
  induction t generalizing i with
  | leaf => exact .here _
  | fork l r hl hr =>
    simp only [walk]
    split
    · exact .right (hr _)
    · exact .left (hl _)

variable (trial : α → Tree α) (fail : α → Prop)

/-- Stop at the first success. Every continuation gets the actual state. -/
def trials : ℕ → α → Tree Bool
  | 0,_ => .leaf true
  | k+1,x => (trial x).bind fun y => if fail y then trials k y else .leaf false

inductive History (x : α) : α → Prop where
  | start : History x x
  | next {y z i} : History x y → (trial y).Reaches z i → fail z → History x z

theorem amplify (x : α) (p : ℝ) (hp : 0 ≤ p)
    (conditional : ∀ y, History trial fail x y → (trial y).prob (fun z _ => fail z) ≤ p)
    (k : ℕ) : (trials trial fail k x).prob (fun b _ => b = true) ≤ p^k := by
  suffices ∀ y, History trial fail x y →
      (trials trial fail k y).prob (fun b _ => b = true) ≤ p^k from this x .start
  induction k with
  | zero => simp [trials,prob,expect]
  | succ k ih =>
    intro y hy
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right (conditional y hy) (pow_nonneg hp k))
    unfold prob
    rw [trials,expectation_bind,mul_comm]
    have scale := (trial y).linear (fun _ _ => 0) (fun z _ => if fail z then 1 else 0) (p^k)
    simp only [const,zero_add] at scale
    rw [← scale]
    apply mono_on
    intro z i hz
    by_cases h : fail z
    · simp only [ite_eq_left h,mul_one]
      exact ih z (.next hy hz h)
    · simp [h,expect]

/-- Repeating a decision on the same bit does not square its error. -/
theorem reuse_counterexample :
    (1/2 : ℝ)^2 < (fork (leaf false) (leaf true)).prob
      (fun b _ => b = true ∧ b = true) := by norm_num [prob,expect]

end
end RealRAM.Random.Tree
