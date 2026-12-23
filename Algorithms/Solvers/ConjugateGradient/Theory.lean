import Algorithms.Solvers.ConjugateGradient.Theory.Krylov
import Algorithms.Solvers.Chebyshev.Theory.Stopping

/-!
# Accelerated convergence of preconditioned conjugate gradient

Use the Chebyshev iterate as an explicit competitor in the Krylov subspace.
The conjugate gradient coefficients need neither the spectral interval nor
its endpoints, even when they coincide.
-/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient
open Chebyshev

variable {n : ℕ} (A B : Vec n →ₗ[ℝ] Vec n) (b x : Vec n) (m M : ℝ)

theorem chebyshev_mem (k : ℕ) :
    solve A B b x m M k - x ∈ krylov A B (b - A x) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [solve_zero]
  | one =>
    rw [solve_one, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (residual_mem A B _ 0))
  | more k prev curr =>
    let S := krylov A B (b - A x) (k+2)
    let y := solve A B b x m M (k+1)
    have corr : B (b - A y) ∈ S := by
      have eq : B (b - A y) = B (b - A x) - B (A (y - x)) := by
        rw [← map_sub, map_sub A, sub_sub_sub_cancel_right]
      rw [eq]
      exact S.sub_mem (residual_mem A B _ _) (image_mem A B _ curr)
    have momentum : y - solve A B b x m M k ∈ S := by
      rw [← sub_sub_sub_cancel_right y _ x]
      exact increasing A B _ (k+1) (Submodule.sub_mem _ curr (increasing A B _ k prev))
    rw [solve_succ_succ]
    dsimp only
    rw [add_sub_right_comm]
    exact S.add_mem (increasing A B _ _ curr)
      (S.smul_mem _ (S.add_mem (S.smul_mem _ corr) (S.smul_mem _ momentum)))

variable {A B b m M} {z : Vec n} (h : Spectrum A B m M) (sol : A z = b)
include h sol

theorem compare (k : ℕ) :
    energy A ((iterate dotProduct A B b x k).x - z) ≤
      energy A (solve A B b x m M k - z) :=
  optimal (admissible_of_spectrum h) sol x k (chebyshev_mem A B b x m M k)

theorem convergence (k : ℕ) :
    energy A ((iterate dotProduct A B b x k).x - z) ≤
      (2 * ratio m M ^ k / (1 + (ratio m M ^ k)^2))^2 * energy A (x - z) :=
  (compare x h sol k).trans (h.convergence x sol k)

theorem accuracy {ε : ℝ} (he : 0 < ε) {k : ℕ} (hk : steps m M ε ≤ k) :
    Real.sqrt (energy A ((iterate dotProduct A B b x k).x - z)) ≤
      ε * Real.sqrt (energy A (x - z)) :=
  (Real.sqrt_le_sqrt (compare x h sol k)).trans (h.accuracy x sol he hk)

theorem stopped {ε : ℝ} (he : 0 < ε) :
    Real.sqrt (energy A
      ((iterate dotProduct A B b x (stopIndex h.positive h.ordered he)).x - z)) ≤
      ε * Real.sqrt (energy A (x - z)) :=
  (Real.sqrt_le_sqrt (compare x h sol _)).trans (h.stopped h.positive h.ordered he x sol)

end MatrixAlgorithms.ConjugateGradient
