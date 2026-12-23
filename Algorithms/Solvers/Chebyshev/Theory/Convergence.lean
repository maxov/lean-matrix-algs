import Algorithms.Solvers.Chebyshev.Theory.Spectrum
import Algorithms.Solvers.Chebyshev.Theory.Weights
import Mathlib.Tactic.Module

/-!
# The Chebyshev energy estimate

If T = (M+m)I − 2BA and r = M−m, the scaled errors satisfy
Cₖ₊₂ = 2T Cₖ₊₁ − r² Cₖ. A second-kind polynomial is needed only in the
proof. We maintain an auxiliary vector v with
‖Cₖ‖² + r²‖v‖² − ‖Tv‖² = r²ᵏ ‖C₀‖² in the energy seminorm.
-/
namespace MatrixAlgorithms.Chebyshev
noncomputable section
variable {n : ℕ} {A B : Vec n →ₗ[ℝ] Vec n} {m M : ℝ}

namespace Spectrum
variable (h : Spectrum A B m M)
include h

local notation "T" => shift A B m M
local notation "r" => (M - m)

private theorem conserved (u v : Vec n) :
    energy A (T u - r^2 • v) + r^2 * energy A u - energy A (T u) =
    r^2 * (energy A (u - T v) + r^2 * energy A v - energy A (T v)) := by
  simp only [energy, map_sub, map_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h.symm (T u) v, h.symm (T v) u, h.shift_symm v u]
  ring

/-- The Chebyshev bound for any sequence satisfying the scaled recurrence. -/
theorem recurrence_bound (C : ℕ → Vec n) (init : C 1 = T (C 0))
    (next : ∀ k, C (k+2) = (2 : ℝ) • T (C (k+1)) - r^2 • C k) (k : ℕ) :
    energy A (C k) ≤ (r^k)^2 * energy A (C 0) := by
  have inv (i : ℕ) : ∃ v,
      C (i+1) = T (C i + T v) - r^2 • v ∧
      energy A (C i) + r^2 * energy A v - energy A (T v) = (r^i)^2 * energy A (C 0) := by
    induction i with
    | zero => exact ⟨0, by simpa using init, by simp [energy]⟩
    | succ i ih =>
      obtain ⟨v, link, eq⟩ := ih
      refine ⟨C i + T v, ?_, ?_⟩
      · rw [next, link]
        simp only [map_add, map_sub, map_smul]
        module
      · rw [link, h.conserved, add_sub_cancel_right, eq, pow_succ]
        ring
  obtain ⟨v, _, eq⟩ := inv k
  linarith only [eq, h.shift_bound v]

variable {b z : Vec n} (x : Vec n) (sol : A z = b)
include sol

/-- Exact interval-dependent factor, including zero steps. No solution
uniqueness or lower bound on the positive eigenvalues of A alone is needed. -/
theorem convergence (k : ℕ) :
    energy A (solve A B b x m M k - z) ≤
      (2 * ratio m M ^ k / (1 + (ratio m M ^ k)^2))^2 * energy A (x - z) := by
  let C := fun i => weight m M i • (solve A B b x m M i - z)
  have base : C 0 = x - z := by simp [C, weight, solve_zero]
  have first : C 1 = T (C 0) := by
    have hm : 0 < M + m := add_pos (h.positive.trans_le h.ordered) h.positive
    rw [base]
    simp only [C, weight, solve_one, shift_apply, ← sol, map_sub]
    rw [smul_sub, smul_add, smul_inv_smul₀ hm.ne']
    module
  have step (k : ℕ) : C (k+2) = (2 : ℝ) • T (C (k+1)) - r^2 • C k := by
    unfold C
    rw [solve_succ_succ]
    dsimp only
    rw [smul_sub, smul_add, smul_inv_smul₀ (weight_pos h.positive h.ordered (k+2)).ne',
      weight]
    simp only [shift_apply, ← sol, map_smul, map_sub]
    module
  have bound := h.recurrence_bound C first step k
  rw [base] at bound
  unfold C at bound
  rw [energy_smul] at bound
  rw [← normalized_eq h.positive h.ordered, div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos (weight_pos h.positive h.ordered k) 2)).mpr
  rwa [mul_comm]

end Spectrum
end
end MatrixAlgorithms.Chebyshev
