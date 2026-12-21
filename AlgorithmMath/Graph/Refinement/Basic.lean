import AlgorithmMath.Graph.Core.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Refinement using any correction that halves the error in the
Laplacian seminorm. The correction may be nonlinear and needs its
guarantee only for right-hand sides in the range of the Laplacian. -/
namespace GraphAlgorithms
open Matrix
open MatrixAlgorithms (Vec)
noncomputable section

structure Correction where
  supports : ∀ {n m}, Graph n m → Prop
  answer : ∀ {n m}, Graph n m → Vec n → Vec n
  contracts : ∀ {n m} (G : Graph n m), supports G → ∀ v,
    G.seminorm (answer G (G.lap *ᵥ v) - v) ≤ (1/2 : ℝ) * G.seminorm v

namespace Correction
variable (S : Correction) {n m : ℕ} (G : Graph n m)

def next (b x : Vec n) := x + S.answer G (b - G.lap *ᵥ x)

def approx (b : Vec n) : ℕ → Vec n
  | 0 => 0
  | i+1 => S.next G b (approx b i)

theorem contract_step (ok : S.supports G) (z x : Vec n) :
    G.seminorm (S.next G (G.lap *ᵥ z) x - z) ≤ (1/2 : ℝ) * G.seminorm (x-z) := by
  have symm : G.seminorm (z-x) = G.seminorm (x-z) := by
    unfold Graph.seminorm
    rw [G.energy_eq, G.energy_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [next, ← mulVec_sub, show x + S.answer G (G.lap *ᵥ (z-x)) - z =
    S.answer G (G.lap *ᵥ (z-x)) - (z-x) by abel, ← symm]
  exact S.contracts G ok _

/-- Relative to *any* exact solution. No inverse, connectivity or
strict positivity assumption, and no division by a possibly zero norm. -/
theorem error (ok : S.supports G) (z : Vec n) (k : ℕ) :
    G.seminorm (S.approx G (G.lap *ᵥ z) k - z) ≤ (1/2 : ℝ)^k * G.seminorm z := by
  induction k with
  | zero =>
    rw [approx, zero_sub, pow_zero, one_mul]
    have eq : G.energy (-z) = G.energy z := by
      rw [G.energy_eq, G.energy_eq]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.neg_apply]
      ring
    simp [Graph.seminorm, eq]
  | succ k ih =>
    rw [approx, pow_succ', mul_assoc]
    exact (S.contract_step G ok z _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end Correction
end
end GraphAlgorithms
