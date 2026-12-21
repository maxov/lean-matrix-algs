import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational spectral grid and binomial moments

For a real eigenvalue a, the binomial replacement on a fixed grid represents
a exactly in expectation. Its second moment increases by (1 - a²) / m.
The proof never divides by either success probability, so it also applies
to the boundary values a = ±1.
-/

namespace MatrixDiscrepancy.Binomial

noncomputable section

def grid (m k : ℕ) : ℝ := 2 * (k : ℝ) / m - 1

def mass (m k : ℕ) (a : ℝ) : ℝ :=
  (m.choose k : ℝ) * ((1 + a) / 2) ^ k * (1 - (1 + a) / 2) ^ (m - k)

theorem grid_abs (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) : |grid m k| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have lo : (0 : ℝ) ≤ 2 * k / m := div_nonneg
    (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hm'.le
  have hi : 2 * (k : ℝ) / m ≤ 2 := (div_le_iff₀ hm').mpr
    (mul_le_mul_of_nonneg_left hk' (by norm_num))
  unfold grid
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mass_nonneg (m k : ℕ) (a : ℝ) (ha : |a| ≤ 1) : 0 ≤ mass m k a := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
    (pow_nonneg (by linarith) _)

theorem mass_sum (m : ℕ) (a : ℝ) : (∑ k ∈ Finset.range (m+1), mass m k a) = 1 := by
  let q := (1 + a) / 2
  calc
    _ = (q + (1 - q)) ^ m := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k _
      unfold mass q
      ring
    _ = 1 := by rw [add_sub_cancel, one_pow]

/-- Marking one success gives a binomial coefficient with one fewer trial. -/
private theorem marked (m k : ℕ) (a : ℝ) :
    mass (m+1) (k+1) a * ((k+1 : ℕ) : ℝ) =
      ((m+1 : ℕ) : ℝ) * ((1+a)/2) * mass m k a := by
  have h : ((m+1 : ℕ) : ℝ) * m.choose k =
      ((m+1).choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m k
  let q := (1+a)/2
  unfold mass
  rw [Nat.add_sub_add_right, pow_succ]
  calc
    _ = (((m+1).choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ)) *
      (q^k * q * (1-q)^(m-k)) := by unfold q; ring
    _ = _ := by rw [← h]; unfold q; ring

private theorem first_index (m : ℕ) (a : ℝ) :
    (∑ k ∈ Finset.range (m+1), mass m k a * (k : ℝ)) = (m : ℝ) * ((1+a)/2) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
    simp_rw [marked, ← Finset.mul_sum, mass_sum, mul_one]

private theorem second_index (m : ℕ) (a : ℝ) :
    (∑ k ∈ Finset.range (m+1), mass m k a * (k : ℝ)^2) =
    (m : ℝ) * ((1+a)/2) * (((m : ℝ) - 1) * ((1+a)/2) + 1) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero]
    calc
      _ = ((n+1 : ℕ) : ℝ) * ((1+a)/2) *
          ((∑ k ∈ Finset.range (n+1), mass n k a * (k : ℝ)) +
          ∑ k ∈ Finset.range (n+1), mass n k a) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, ← mul_assoc, marked, Nat.cast_add k 1, Nat.cast_one]
        ring
      _ = _ := by rw [first_index, mass_sum, Nat.cast_succ, add_sub_cancel_right]

/-- Total mass, exact eigenvalue reconstruction, and the grid's second moment.
These are polynomial identities in a, independent of the sign of the weights. -/
theorem moments (m : ℕ) (a : ℝ) (hm : 0 < m) :
    (∑ k ∈ Finset.range (m+1), mass m k a) = 1 ∧
    (∑ k ∈ Finset.range (m+1), mass m k a * grid m k) = a ∧
    (∑ k ∈ Finset.range (m+1), mass m k a * (grid m k)^2) =
      a^2 + (1-a^2)/m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨mass_sum m a, ?_, ?_⟩
  · calc
      _ = 2 / (m : ℝ) * (∑ k ∈ Finset.range (m+1), mass m k a * k) -
          ∑ k ∈ Finset.range (m+1), mass m k a := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold grid
        ring
      _ = a := by rw [first_index, mass_sum]; field_simp; ring
  · calc
      _ = 4 / (m : ℝ)^2 * (∑ k ∈ Finset.range (m+1), mass m k a * (k : ℝ)^2) -
          4 / (m : ℝ) * (∑ k ∈ Finset.range (m+1), mass m k a * k) +
          ∑ k ∈ Finset.range (m+1), mass m k a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold grid
        ring
      _ = a^2 + (1-a^2)/m := by
        rw [second_index, first_index, mass_sum]
        field_simp
        ring

end
end MatrixDiscrepancy.Binomial
