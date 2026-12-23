import Applications.Cut.Nonuniform.Relaxation.Theory.Tolerance
import Applications.Cut.Nonuniform.Components.Theory.Basic

/-!
# Reduction of nonuniform sparsest cut to one additive SDP solve

Run freeCut first. If it returns a cut, Q may be any placeholder.
Otherwise provide a SolverPoint, and give the rounder independent bit
arrays. The last theorem proves existence of a suitable rational point,
without giving an implementation of the optimization step.
-/
namespace SC
open Finset
variable {V : Type} [Fintype V] [LinearOrder V]

def run (C D Q : V → V → ℚ) {m : ℕ} (w : Fin m → Fin (tapeLength Q) → Bool) : Finset V :=
  match freeCut C D with
  | some S => S
  | none => fromBits Q C D w

theorem rounding_reduction (C D Q : V → V → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y)
    (h : freeCut C D = none → SolverPoint C D Q) (t : ℕ) :
    1 - (1/2:ℝ)^t ≤ prob (fun w : Fin (67108864*t) → Fin (tapeLength Q) → Bool =>
      achieves C D (2 * sdpValue (realWeights C) (realWeights D)) (run C D Q w)) := by
  classical
  have hn := two_le_card_of_demand hD
  cases hf : freeCut C D with
  | some S =>
    obtain ⟨hp,hz⟩ := freeCut_some hf
    have h0 := sdpValue_nonneg (realWeights_nonneg hc) (realWeights D)
    have hS : achieves C D (2 * sdpValue (realWeights C) (realWeights D)) S := by
      refine ⟨hp, ?_⟩
      rw [hz, zero_div, Rat.cast_zero]
      positivity
    simp only [run, hf, prob, ite_eq_left hS, av_const]
    exact sub_le_self _ (by positivity)
  | none =>
    have hl := tolerance_le hc hw hD (freeCut_none hc hw hf)
    obtain ⟨hr,hb⟩ := h hf
    simp only [run, hf]
    exact high_probability C D Q hc hw hn hr (by linarith only [hl,hb]) t

/-- One rational matrix works at every confidence level. The guarantee is
relative to the real SDP infimum and includes the zero-optimum case. -/
theorem rational_guarantee (C D : V → V → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y) :
    ∃ Q, SolverPoint C D Q ∧ ∀ t : ℕ,
      1 - (1/2:ℝ)^t ≤ prob (fun w : Fin (67108864*t) → Fin (tapeLength Q) → Bool =>
        achieves C D (2 * sdpValue (realWeights C) (realWeights D)) (run C D Q w)) := by
  obtain ⟨Q, hQ⟩ := solver_point_exists hc hw hD
  exact ⟨Q,hQ,rounding_reduction C D Q hc hw hD (fun _ => hQ)⟩

end SC
