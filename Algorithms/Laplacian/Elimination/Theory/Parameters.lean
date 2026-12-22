import Algorithms.Laplacian.Elimination.Theory.LogarithmicSplit

/-! Sufficient integer input parameters for real error tolerances.
The precision controls the solution and the copy count controls the factor. -/
namespace GraphAlgorithms.Elim
noncomputable section
variable {n k a : ℕ} {ε : ℝ}

def precision (ε : ℝ) := Nat.clog 2 ⌈ε⁻¹⌉₊

theorem precision_le (he : 0 < ε) : ((2:ℝ)^precision ε)⁻¹ ≤ ε := by
  apply inv_le_of_inv_le₀ he
  exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈ε⁻¹⌉₊)

def copiesFor (n k : ℕ) (ε : ℝ) := 256 * ⌈ε⁻¹⌉₊ ^ 2 * levels n k ^ 2

theorem copiesFor_pos (n k : ℕ) (he : 0 < ε) : 0 < copiesFor n k ε := by
  have := levels_pos n k
  have : 0 < ⌈ε⁻¹⌉₊ := Nat.ceil_pos.mpr (by positivity)
  unfold copiesFor
  positivity

theorem copiesFor_le (n k : ℕ) (he : 0 < ε) :
    16 * (4 * (levels n k : ℝ) / ε)^2 ≤ copiesFor n k ε := by
  unfold copiesFor
  push_cast
  rw [div_eq_mul_inv,show 16 * (4 * (levels n k : ℝ) * ε⁻¹)^2 =
    256 * (ε⁻¹)^2 * (levels n k : ℝ)^2 by ring]
  gcongr
  exact Nat.le_ceil _

theorem levels_polynomial (hk : k ≤ n^a) :
    levels n k ≤ (1+a) * (1 + Nat.clog 2 n) := by
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) a
  rw [← pow_mul] at h
  have z := Nat.clog_le_of_le_pow (hk.trans h)
  unfold levels
  rw [add_mul,one_mul,mul_add a,mul_one,mul_comm a (Nat.clog 2 n)]
  omega

end
end GraphAlgorithms.Elim
