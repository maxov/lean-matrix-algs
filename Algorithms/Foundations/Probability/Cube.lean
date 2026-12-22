module

public import Algorithms.Foundations.Probability.Uniform
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Uniform finite averages, sign projections and cube symmetries.
The SC namespace preserves the original sparsest-cut API. -/

@[expose] public section
noncomputable section
open Finset
namespace SC
open RAMLib.Random
abbrev av {α : Type} [Fintype α] (f : α → ℝ) := RAMLib.Random.mean f
def sg (b : Bool) : ℝ := if b then 1 else -1
def proj {I : Type} [Fintype I] (v : I → ℝ) (ε : I → Bool) : ℝ :=
  ∑ i, sg (ε i) * v i
def energy {I : Type} [Fintype I] (v : I → ℝ) : ℝ := ∑ i, (v i)^2
variable {α β : Type} [Fintype α]
theorem av_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g :=
  mean_mono h
theorem av_const [Nonempty α] (c : ℝ) : av (fun _ : α => c) = c :=
  mean_const c
theorem av_add (f g : α → ℝ) : av (fun a => f a + g a) = av f + av g :=
  mean_add f g
theorem av_sub (f g : α → ℝ) : av (fun a => f a - g a) = av f - av g := by
  simp only [av, RAMLib.Random.mean, sum_sub_distrib, sub_div]
theorem av_mul (c : ℝ) (f : α → ℝ) : av (fun a => c * f a) = c * av f :=
  mean_scale c f
theorem av_sum (s : Finset β) (f : α → β → ℝ) :
    av (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, av (fun a => f a b) := by
  unfold av RAMLib.Random.mean
  rw [sum_comm, sum_div]
theorem av_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
  div_nonneg (sum_nonneg (fun a _ => h a)) (by positivity)

theorem av_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : A → ℝ) (g : B → ℝ) (h : ∀ a, f a = g (e a)) : av f = av g :=
  mean_equiv e h

theorem av_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    av f = av (fun a => av (fun b => f (a,b))) :=
  mean_prod f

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
