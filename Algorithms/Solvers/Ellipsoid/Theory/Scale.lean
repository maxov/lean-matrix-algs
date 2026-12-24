module

public import Algorithms.Solvers.Ellipsoid.Theory.Basic
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A binary length bound for the ratio of two rational radii. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid

/-- The least nonnegative exponent b with |R| ≤ 2^b ρ, for positive ρ.
Subtracting one before division handles exact powers of two. -/
def scaleBits (R ρ : ℚ) : ℕ :=
  let q := R / ρ
  ((q.num.natAbs - 1) / q.den).size

theorem scaleBits_le_iff {R ρ : ℚ} (hp : 0 < ρ) {b : ℕ} :
    scaleBits R ρ ≤ b ↔ |(R:ℝ)| ≤ 2^b * (ρ:ℝ) := by
  let q := R / ρ
  have hp' : 0 < (ρ:ℝ) := Rat.cast_pos.mpr hp
  have habs : |(q : ℝ)| = |(R : ℝ)| / (ρ:ℝ) := by
    simp only [q, Rat.cast_div, abs_div, abs_of_pos hp']
  have eq : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast q.num_div_den.symm
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  change ((q.num.natAbs - 1) / q.den).size ≤ b ↔ _
  rw [Nat.size_le, Nat.div_lt_iff_lt_mul q.den_pos, ← div_le_iff₀ hp', ← habs,
    eq, abs_div, abs_of_pos hd, div_le_iff₀ hd, ← Int.cast_abs, ← Nat.cast_natAbs]
  have h : 0 < 2^b * q.den := Nat.mul_pos (by positivity) q.den_pos
  exact Iff.trans (show q.num.natAbs - 1 < 2^b * q.den ↔ q.num.natAbs ≤ 2^b * q.den by omega)
    (by norm_cast)

theorem scaleBits_spec (R ρ : ℚ) (hp : 0 < ρ) :
    (R:ℝ) ≤ 2 ^ scaleBits R ρ * (ρ:ℝ) :=
  (le_abs_self _).trans ((scaleBits_le_iff hp).mp le_rfl)

end MatrixAlgorithms.Ellipsoid
