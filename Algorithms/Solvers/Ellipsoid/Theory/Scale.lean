module

public import Algorithms.Solvers.Ellipsoid.Theory.Basic
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum

/-! A binary length bound for the ratio of two rational radii. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid

def scaleBits (R ρ : ℚ) : ℕ := (R / ρ).num.natAbs.size

theorem scaleBits_spec (R ρ : ℚ) (hp : 0 < ρ) :
    (R:ℝ) ≤ 2 ^ scaleBits R ρ * (ρ:ℝ) := by
  rw [← div_le_iff₀ (Rat.cast_pos.mpr hp),← Rat.cast_div]
  let q := R / ρ
  have hn : (q:ℝ) ≤ (q.num.natAbs : ℝ) := by
    have eq : (q:ℝ) = (q.num:ℝ) / q.den := by
      exact_mod_cast q.num_div_den.symm
    have one : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    rw [eq,Nat.cast_natAbs,Int.cast_abs]
    exact (le_abs_self _).trans (by
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le one)]
      exact div_le_self (abs_nonneg _) one)
  exact hn.trans (by exact_mod_cast (Nat.lt_size_self q.num.natAbs).le)

end MatrixAlgorithms.Ellipsoid
