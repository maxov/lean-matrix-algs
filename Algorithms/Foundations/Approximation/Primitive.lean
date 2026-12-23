module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! Integrate an even polynomial term by term. The error in a
normalized integral includes the error in the normalizing constant. -/
@[expose] public section
noncomputable section
namespace RAMLib.Approximation
open MeasureTheory Finset

def primitive (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, c i * (x^(2*i+1) / ((2*i:ℕ)+1:ℝ))

theorem primitive_error {f : ℝ → ℝ} (cont : Continuous f) {x ε : ℝ} (pos : 0 ≤ x)
    {c : ℕ → ℝ} {n : ℕ}
    (bound : ∀ t ∈ Set.Icc 0 x, |(∑ i ∈ range n, c i * t^(2*i)) - f t| ≤ ε) :
    |primitive c n x - ∫ t in (0:ℝ)..x, f t| ≤ ε*x := by
  let g := fun (i : ℕ) (t : ℝ) => c i * t^(2*i)
  have continuous (i) : Continuous (g i) := by unfold g; fun_prop
  have eq : primitive c n x = ∫ t in (0:ℝ)..x, ∑ i ∈ range n, g i t := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous i).intervalIntegrable ..)]
    simp [primitive,g,intervalIntegral.integral_const_mul,integral_pow]
  rw [eq,← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (cont.intervalIntegrable ..),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq
    (by rw [sub_zero,abs_of_nonneg pos])
  intro t ht
  rw [Set.uIoc_of_le pos] at ht
  exact (Real.norm_eq_abs _).le.trans (bound t ⟨ht.1.le,ht.2⟩)

theorem ratio_error {a b u v ε δ : ℝ} (pos : 0 < b) (dom : |a| ≤ b)
    (large : 1 ≤ v) (num : |u-a| ≤ ε) (den : |v-b| ≤ δ) :
    |u/v - a/b| ≤ ε + δ := by
  have vp : 0 < v := zero_lt_one.trans_le large
  have err : 0 ≤ ε + δ := add_nonneg ((abs_nonneg _).trans num) ((abs_nonneg _).trans den)
  rw [div_sub_div _ _ vp.ne' pos.ne',abs_div,abs_of_pos (mul_pos vp pos),
    div_le_iff₀ (mul_pos vp pos),show u*b-v*a = (u-a)*b-(v-b)*a by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos pos]
  calc
    _ ≤ ε*b+δ*b := add_le_add (mul_le_mul_of_nonneg_right num pos.le)
      (mul_le_mul den dom (abs_nonneg _) ((abs_nonneg _).trans den))
    _ = (ε+δ)*b := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left pos.le large) err

end RAMLib.Approximation
