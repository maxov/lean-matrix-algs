import Algorithms.Cut.Nonuniform.Embedding.Theory.Base

noncomputable section
open Finset
namespace SC
variable {α β : Type} [Fintype α]
theorem av_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)
theorem av_const [Nonempty α] (c : ℝ) : av (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [av, nsmul_eq_mul, mul_div_cancel_left₀ _ h]
theorem av_add (f g : α → ℝ) : av (fun a => f a + g a) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]
theorem av_sub (f g : α → ℝ) : av (fun a => f a - g a) = av f - av g := by
  simp only [av, sum_sub_distrib, sub_div]
theorem av_mul (c : ℝ) (f : α → ℝ) : av (fun a => c * f a) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]
theorem av_sum (s : Finset β) (f : α → β → ℝ) :
    av (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, av (fun a => f a b) := by
  unfold av
  rw [sum_comm, sum_div]
theorem av_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
  div_nonneg (sum_nonneg (fun a _ => h a)) (by positivity)

theorem av_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : A → ℝ) (g : B → ℝ) (h : ∀ a, f a = g (e a)) : av f = av g := by
  unfold av
  rw [Fintype.card_congr e, Fintype.sum_equiv e f g h]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Flip a set of coordinates on the Boolean cube. The moment recurrences
use singletons and the antipodal argument also uses the full set. -/
def toggle (t : Finset I) (ε : I → Bool) (i : I) : Bool :=
  if i ∈ t then !(ε i) else ε i

omit [Fintype I] in
theorem toggle_twice (t : Finset I) (ε : I → Bool) :
    toggle t (toggle t ε) = ε := by
  funext i
  by_cases hi : i ∈ t <;> simp [toggle, hi]

theorem sum_toggle (t : Finset I) (f : (I → Bool) → ℝ) :
    ∑ ε, f (toggle t ε) = ∑ ε, f ε :=
  Equiv.sum_comp (Function.Involutive.toPerm (toggle t) (toggle_twice t)) f

end SC
