import Algorithms.Matrix.Core.Theory.Types
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral interval for preconditioned Chebyshev iteration

The action of BA need only be self-adjoint in the energy seminorm of A.
The inequalities compare ABA with mA and MA. They allow a common nullspace,
including singular graph Laplacians, and do not require diagonalizing BA.
-/
namespace MatrixAlgorithms.Chebyshev

variable {n : ℕ}

structure Spectrum (A B : Vec n →ₗ[ℝ] Vec n) (m M : ℝ) : Prop where
  positive : 0 < m
  ordered : m ≤ M
  symm : ∀ x y, dotProduct (A x) y = dotProduct (A y) x
  precond : ∀ x y, dotProduct (A x) (B (A y)) = dotProduct (A y) (B (A x))
  nonneg : ∀ x, 0 ≤ dotProduct (A x) x
  bounds : ∀ x, m * dotProduct (A x) x ≤ dotProduct (A x) (B (A x)) ∧
    dotProduct (A x) (B (A x)) ≤ M * dotProduct (A x) x

noncomputable section
variable (A B : Vec n →ₗ[ℝ] Vec n) (m M : ℝ)

def energy (x : Vec n) := dotProduct (A x) x

theorem energy_smul (a : ℝ) (x : Vec n) : energy A (a • x) = a ^ 2 * energy A x := by
  simp only [energy, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Zero energy for a positive semidefinite form implies orthogonality to
every image vector, including for a singular operator. -/
theorem orthogonal_of_energy_zero {A : Vec n →ₗ[ℝ] Vec n}
    (symm : ∀ x y, dotProduct (A x) y = dotProduct (A y) x)
    (nonneg : ∀ x, 0 ≤ energy A x) {z : Vec n} (eq : energy A z = 0) (x : Vec n) :
    dotProduct (A x) z = 0 := by
  by_contra hn
  let t := (energy A x + 1) / dotProduct (A x) z
  have id : t * dotProduct (A x) z = energy A x + 1 := div_mul_cancel₀ _ hn
  have p := nonneg (x - t • z)
  simp only [energy, map_sub, map_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, symm z x] at p id eq
  rw [eq, mul_zero, sub_zero, id] at p
  linarith [show 0 ≤ dotProduct (A x) x from nonneg x]

/-- The shifted operator has spectrum in [−(M−m), M−m] in A-energy. -/
def shift : Vec n →ₗ[ℝ] Vec n := (M + m) • LinearMap.id - (2 : ℝ) • B.comp A

theorem shift_apply (x : Vec n) :
    shift A B m M x = (M + m) • x - (2 : ℝ) • B (A x) := rfl

namespace Spectrum
variable {A B m M} (h : Spectrum A B m M)
include h

theorem shift_symm (x y : Vec n) :
    dotProduct (A x) (shift A B m M y) = dotProduct (A y) (shift A B m M x) := by
  simp only [shift_apply, dotProduct_sub, dotProduct_smul, h.symm x y, h.precond x y]

private theorem rayleigh (x : Vec n) :
    -(M - m) * energy A x ≤ dotProduct (A x) (shift A B m M x) ∧
    dotProduct (A x) (shift A B m M x) ≤ (M - m) * energy A x := by
  obtain ⟨lo, hi⟩ := h.bounds x
  simp only [shift_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul, energy]
  constructor <;> linarith only [lo, hi]

/-- Polarization of the two Rayleigh inequalities. -/
private theorem polarize (x y : Vec n) :
    2 * dotProduct (A x) (shift A B m M y) ≤ (M - m) * (energy A x + energy A y) := by
  have lo := (h.rayleigh (x - y)).1
  have hi := (h.rayleigh (x + y)).2
  simp only [energy, map_sub, map_add, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub, h.shift_symm y x] at lo hi ⊢
  linarith only [lo, hi]

/-- No division by the spectral width. The zero-width case gives exact energy
after one step. -/
theorem shift_bound (x : Vec n) :
    energy A (shift A B m M x) ≤ (M - m)^2 * energy A x := by
  let y := shift A B m M x
  change energy A y ≤ _
  rcases h.ordered.eq_or_lt with e | e
  · have p := h.polarize y x
    change 2 * energy A y ≤ _ at p
    rw [e, sub_self, zero_mul] at p
    rw [e, sub_self]
    linarith
  · have p := h.polarize y ((M - m) • x)
    rw [map_smul, dotProduct_smul, smul_eq_mul, energy_smul] at p
    change 2 * ((M - m) * energy A y) ≤ _ at p
    apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
    linarith only [p]

end Spectrum
end
end MatrixAlgorithms.Chebyshev
