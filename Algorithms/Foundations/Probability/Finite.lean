module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite expectations for discrete sources. Refreshing a coordinate
preserves the law of a uniform table, even for an arbitrary payoff that
examines the whole table. -/
@[expose] public section
namespace RAMLib.Random
open Finset
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β]

def mean (f : α → ℝ) := (∑ a, f a) / Fintype.card α

theorem mean_equiv (e : α ≃ β) {f : α → ℝ} {g : β → ℝ}
    (same : ∀ a, f a = g (e a)) : mean f = mean g := by
  rw [mean,mean,Fintype.sum_equiv e f g same,Fintype.card_congr e]

theorem mean_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

@[simp] theorem mean_const [Nonempty α] (c : ℝ) : mean (fun _ : α => c) = c := by
  have pos : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,div_eq_mul_inv,mul_comm,pos]

theorem mean_add (f g : α → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  rw [mean,sum_add_distrib,add_div]; rfl

theorem mean_scale (c : ℝ) (f : α → ℝ) :
    mean (fun i => c * f i) = c * mean f := by rw [mean,← mul_sum,mul_div_assoc]; rfl

theorem mean_sum [Fintype ι] (f : α → ι → ℝ) :
    mean (fun a => ∑ i, f a i) = ∑ i, mean (fun a => f a i) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem mean_prod (f : α × β → ℝ) :
    mean f = mean (fun a => mean fun b => f (a,b)) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem mean_comm (f : α → β → ℝ) :
    mean (fun a => mean (f a)) = mean (fun b => mean fun a => f a b) := by
  simp only [mean,← sum_div]
  rw [sum_comm]
  ring

variable [Fintype ι] [DecidableEq ι]

/-- An independent fresh word replaces any fixed coordinate. The
payoff can select all later accesses based on this value. -/
theorem refresh [Nonempty α] (i : ι) (f : (ι → α) → ℝ) :
    mean f = mean (fun x => mean fun z => f (Function.update x i z)) := by
  let swap (v : (ι → α) × α) := (Function.update v.1 i v.2,v.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨x,z⟩
    simp [swap]
  have h := mean_equiv (inv.toPerm)
    (f := fun v => f v.1) (g := fun v => f (swap v).1) (fun v => by
      change f v.1 = f (swap (swap v)).1
      rw [inv v])
  rw [mean_prod,mean_prod (fun v => f (swap v).1)] at h
  simpa only [mean_const,swap] using h

/-- Probability mass of the deterministic image of a uniform source. -/
def mass [DecidableEq β] (g : α → β) (b : β) :=
  mean fun a => if g a = b then (1:ℝ) else 0

omit [Fintype β] in
theorem mass_nonneg [DecidableEq β] (g : α → β) (b : β) : 0 ≤ mass g b :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> simp) (Nat.cast_nonneg _)

theorem mean_map [DecidableEq β] (g : α → β) (f : β → ℝ) :
    mean (fun a => f (g a)) = ∑ b, mass g b * f b := by
  simp only [mass,mean,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm (s := (univ : Finset β))]
  simp

theorem mass_sum [Nonempty α] [DecidableEq β] (g : α → β) : ∑ b, mass g b = 1 := by
  simpa using (mean_map g (fun _ => 1)).symm

omit [Fintype β] in
theorem mass_pair {γ δ : Type} [Fintype γ] [DecidableEq β] [DecidableEq δ]
    (g : α → β) (h : γ → δ) (b : β) (d : δ) :
    mass (fun x : α × γ => (g x.1,h x.2)) (b,d) = mass g b * mass h d := by
  unfold mass
  rw [mean_prod]
  simp only [mean,Prod.mk.injEq,ite_and]
  simp only [sum_ite_irrel,sum_const_zero,ite_div,zero_div,
    div_mul_eq_mul_div,sum_mul,ite_mul,one_mul,zero_mul]

omit [Fintype β] in
theorem mass_pi [DecidableEq β] (g : α → β) (t : ι → β) :
    mass (fun x : ι → α => g ∘ x) t = ∏ i, mass g (t i) := by
  simp only [mass,mean,prod_div_distrib]
  rw [Fintype.prod_sum (fun i a => if g a = t i then (1:ℝ) else 0)]
  simp only [Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases e : g ∘ x = t
  · subst t; simp
  obtain ⟨i,ne⟩ := Function.ne_iff.mp e
  rw [ite_eq_right e,prod_eq_zero (mem_univ i) (ite_eq_right ne)]

end
end RAMLib.Random

namespace RAMLib.Random
noncomputable section
variable {α ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [Nonempty α]

/-- Split off the next block of fresh coordinates. The continuation
may examine every other cell, but does not reread the consumed block. -/
theorem fresh {i : ι → κ} (hi : Function.Injective i) (f : (ι → α) → (κ → α) → ℝ)
    (away : ∀ z x y, (∀ j, (¬ ∃ a, i a = j) → x j = y j) → f z x = f z y) :
    mean (fun x : κ → α => f (x ∘ i) x) = mean (fun z => mean (f z)) := by
  let swap (v : (ι → α) × (κ → α)) := (v.2 ∘ i,Function.extend i v.1 v.2)
  have inv : Function.Involutive swap := by
    rintro ⟨z,x⟩
    apply Prod.ext
    · funext a; exact hi.extend_apply z x a
    funext j
    change Function.extend i (x ∘ i) (Function.extend i z x) j = x j
    by_cases h : ∃ a, i a = j
    · obtain ⟨a,rfl⟩ := h
      exact hi.extend_apply _ _ _
    rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]
  have h := mean_equiv inv.toPerm
    (f := fun v => f (v.2 ∘ i) v.2) (g := fun v => f v.1 v.2) (fun v =>
      away _ _ _ fun j hj => (Function.extend_apply' v.1 v.2 j hj).symm)
  rw [mean_prod,mean_prod (fun v => f v.1 v.2)] at h
  simpa only [mean_const] using h

theorem project {i : ι → κ} (hi : Function.Injective i) (f : (ι → α) → ℝ) :
    mean (fun x : κ → α => f (x ∘ i)) = mean f := by
  simpa using fresh hi (fun z _ => f z) (by intros; rfl)

end
end RAMLib.Random
