import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases

noncomputable section
open Finset
namespace SC
def av {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)
def mean {α : Type} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ a ∈ s, f a) / (s.card : ℝ)
def ball {V : Type} [Fintype V] (d : V → V → ℝ) (x : V) (r : ℝ) : Finset V :=
  univ.filter (fun y => d x y ≤ r)
def sg (b : Bool) : ℝ := if b then 1 else -1
def proj {I : Type} [Fintype I] (v : I → ℝ) (ε : I → Bool) : ℝ :=
  ∑ i, sg (ε i) * v i
def energy {I : Type} [Fintype I] (v : I → ℝ) : ℝ := ∑ i, (v i)^2
structure Valid {V : Type} (d : V → V → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  nonneg : ∀ x y, 0 ≤ d x y

/-- A squared Euclidean representation supplies all the metric conditions
except the triangle inequalities. -/
theorem Valid.of_energy {V I : Type} [Fintype I] {d : V → V → ℝ} (v : V → I → ℝ)
    (hv : ∀ x y, energy (v x - v y) = d x y)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) : Valid d where
  self x := by simp [← hv, energy]
  symm x y := by
    rw [← hv, ← hv]
    exact sum_congr rfl fun i _ => sub_sq_comm (v x i) (v y i)
  tri := ht
  nonneg x y := by rw [← hv]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem dist_of_gram {V I : Type} [Fintype I] (v : V → I → ℝ) (x y : V) :
    energy (v x - v y) =
      (∑ i, v x i * v x i) + (∑ i, v y i * v y i) - 2 * ∑ i, v x i * v y i := by
  simp only [energy, Pi.sub_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

end SC
