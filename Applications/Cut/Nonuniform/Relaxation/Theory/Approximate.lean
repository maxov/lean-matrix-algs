import Applications.Cut.Nonuniform.Relaxation.Theory.Normalize
import Applications.Cut.Nonuniform.Elimination.Theory.PivotSize
import Applications.Cut.Nonuniform.Relaxation.Theory.Perturb
import Applications.Cut.Nonuniform.Relaxation.Theory.Zero

/-!
# From any certified SDP objective bound to the returned cut

An additive solver error can be budgeted using any positive lower bound
on the SDP. The ratio comparison also applies when a capacity is zero.
-/

namespace SC
open Finset
variable {V : Type} [Fintype V] [LinearOrder V]

/-- The returned set has positive demand and sparsity bounded in terms
of an objective upper bound. Here B is expressed in SDP units. -/
def achieves (C D : V → V → ℚ) (B : ℝ) (S : Finset V) : Prop :=
  0 < rationalCutCost D S ∧
    ((rationalCutCost C S / rationalCutCost D S : ℚ) : ℝ) ≤
    2415919104 * Real.sqrt (Real.log (Fintype.card V : ℝ)) * B

theorem guaranteed_rounding (C D Q : V → V → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hn : 2 ≤ Fintype.card V) (h : Ready D Q) {B : ℝ} (hb : (gramCost C Q : ℝ) ≤ B) (m : ℕ) :
    1 - (1 - 1/67108864)^m ≤ prob (fun w : Fin m → GramSeed Q =>
      achieves C D B (roundGram Q C D w)) := by
  have hp : 0 < cost (realWeights D) (gramDist Q) := by rw [h.norm]; norm_num
  apply (gram_rounding Q h.symm h.psd h.tri hn C D hc hw hp m).trans
  apply prob_mono
  intro w hw'
  obtain ⟨hpos, hle⟩ := hw'
  rw [h.norm, mul_one, loss_formula, ← gramCost_cast] at hle
  unfold achieves
  rw [← Rat.cast_pos (K := ℝ), Rat.cast_div, rationalCutCost_cast, rationalCutCost_cast]
  exact ⟨hpos, ((div_le_iff₀ hpos).mpr hle).trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩

theorem additive_solver (C D Q : V → V → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hn : 2 ≤ Fintype.card V) (h : Ready D Q) {b : ℝ}
    (hl : b ≤ sdpValue (realWeights C) (realWeights D))
    (hu : (gramCost C Q : ℝ) ≤ sdpValue (realWeights C) (realWeights D) + b) (m : ℕ) :
    1 - (1 - 1/67108864)^m ≤ prob (fun w : Fin m → GramSeed Q =>
      achieves C D (2 * sdpValue (realWeights C) (realWeights D)) (roundGram Q C D w)) :=
  guaranteed_rounding C D Q hc hw hn h (by linarith only [hl, hu]) m

omit [LinearOrder V] in
theorem perturb_cost {W d d' : V → V → ℝ} (hw : ∀ x y, 0 ≤ W x y)
    {e : ℝ} (h : ∀ x y, d x y ≤ d' x y ∧ d' x y ≤ d x y + e) :
    cost W d ≤ cost W d' ∧ cost W d' ≤ cost W d + cost W (fun _ _ => 1) * e := by
  constructor
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (h x y).1 (hw x y)
  · calc
      _ ≤ cost W (fun x y => d x y + e) := sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (h x y).2 (hw x y)
      _ = _ := by simp only [cost, mul_add, sum_add_distrib, mul_one, sum_mul]

end SC
