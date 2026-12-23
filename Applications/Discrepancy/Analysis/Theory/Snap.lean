import Applications.Discrepancy.Progress.Theory.Run
import Applications.Discrepancy.Analysis.Theory.Quantitative
import Mathlib.Algebra.Order.Round

/-!
# Nearest-grid updates

The mesh is the cube of the dyadic step. Rounding is to a nearest grid
point, with ties rounded toward positive infinity. The map on rationals
below computes the same increments as the real formulas.
-/

namespace MatrixDiscrepancy
open StepCount

/-- Reciprocal of the mesh for halving level k. -/
def meshDenom (k : ℕ) : ℕ := 2 ^ (3 * k)

noncomputable def rnd (k : ℕ) (w : ℝ) : ℝ :=
  step k ^ 3 * (round (w / step k ^ 3) : ℝ)

noncomputable def err (k : ℕ) (w : ℝ) : ℝ :=
  (rnd k w - w) / step k ^ 3

theorem err_bound (k : ℕ) (w : ℝ) : |err k w| ≤ 1 / 2 := by
  have hp := step_pos k
  rw [err, rnd, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 hp.ne'), abs_sub_comm]
  exact abs_sub_round _

theorem rnd_eq (k : ℕ) (w : ℝ) : rnd k w = w + step k ^ 3 * err k w := by
  rw [err, mul_div_cancel₀ _ (pow_ne_zero 3 (step_pos k).ne'), add_sub_cancel]

theorem rnd_mono (k : ℕ) : Monotone (rnd k) := by
  intro x y h
  have hp := step_pos k
  unfold rnd
  rw [round_eq, round_eq]
  refine mul_le_mul_of_nonneg_left (Int.cast_le.mpr (Int.floor_mono ?_)) (by positivity)
  exact add_le_add_left (div_le_div_of_nonneg_right h (by positivity)) _

/-- The endpoints of the allowed increments already lie on the grid. -/
theorem rnd_bound (k : ℕ) {h : ℝ} (hh : |h| ≤ 1) :
    |rnd k (step k * h)| ≤ step k := by
  have hp := step_pos k
  have hg : step k / step k ^ 3 = (((2:ℤ)^k)^2 : ℤ) := by
    unfold step
    push_cast
    field_simp
  have hfix : rnd k (step k) = step k := by
    rw [rnd, hg, round_intCast, ← hg, mul_div_cancel₀ _ (pow_ne_zero 3 hp.ne')]
  have hfix' : rnd k (-step k) = -step k := by
    rw [rnd, neg_div, hg, ← Int.cast_neg, round_intCast, Int.cast_neg, ← hg,
      mul_neg, mul_div_cancel₀ _ (pow_ne_zero 3 hp.ne')]
  have hmul : |step k * h| ≤ step k := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hh
  rw [abs_le] at hmul ⊢
  exact ⟨hfix'.symm.trans_le (rnd_mono k hmul.1), (rnd_mono k hmul.2).trans_eq hfix⟩

theorem grid_mesh (k : ℕ) : step k ^ 3 = 1 / (meshDenom k : ℝ) := by
  unfold step meshDenom
  rw [div_pow, one_pow, Nat.mul_comm 3, pow_mul]
  push_cast
  rfl

/-- Each rounded increment has a canonical integer numerator. -/
theorem rnd_grid (k : ℕ) (w : ℝ) :
    rnd k w = (mkRat (round (w / step k ^ 3)) (meshDenom k) : ℝ) := by
  have hg : (0 : ℝ) < meshDenom k := by unfold meshDenom; positivity
  rw [rnd, Rat.cast_mkRat_of_ne_zero _ hg.ne', grid_mesh, one_div, div_eq_mul_inv,
    mul_comm ((meshDenom k : ℝ)⁻¹)]
  ring

/-- Computable integer witness when the input increment is rational. -/
def rationalIndex (k : ℕ) (w : ℚ) : ℤ := round (w * (meshDenom k : ℚ))

def rndRat (k : ℕ) (w : ℚ) : ℚ := mkRat (rationalIndex k w) (meshDenom k)

theorem rationalIndex_eq (k : ℕ) (w : ℚ) :
    rationalIndex k w = round ((w : ℝ) / step k ^ 3) := by
  have h := Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono (w * (meshDenom k : ℚ))
  unfold rationalIndex
  rw [grid_mesh, one_div, div_inv_eq_mul]
  change round ((w * (meshDenom k : ℚ) : ℚ) : ℝ) = _ at h
  simpa only [Rat.cast_mul, Rat.cast_natCast] using h.symm

theorem rndRat_cast (k : ℕ) (w : ℚ) :
    (rndRat k w : ℝ) = rnd k w := by
  rw [rndRat, rationalIndex_eq, rnd_grid]

end MatrixDiscrepancy
