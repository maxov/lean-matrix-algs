import Algorithms.Graph.Basic.Theory.Approximation
import Algorithms.Solvers.Factorization.Theory

/-! Sparse refinement in the Laplacian seminorm. No choice of representative
of a solution modulo the kernel is required. -/
namespace GraphAlgorithms.Graph
open Matrix Finset MatrixAlgorithms.SparseFactor
open MatrixAlgorithms (Vec)
noncomputable section
variable {n m : ℕ} (G : Graph n m)

theorem lap_zero_of_energy {x : Vec n} (h : G.energy x = 0) : G.lap *ᵥ x = 0 := by
  rw [energy_eq] at h
  have flux_zero : G.flux x = 0 := by
    funext i
    have term := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (G.nonneg j) (sq_nonneg (x (G.src j) - x (G.dst j))))).mp h i (mem_univ _)
    simpa [flux] using term
  rw [lap_apply,flux_zero,mulVec_zero]

/-- Spectral equivalence forces transformed residuals to vanish wherever
the diagonal is zero, even if several connected components are present. -/
theorem compatible_of_bounds (ops : List (Edit n)) (d : Vec n)
    (bounds : ∀ u, let e := G.energy (run (transposed ops) u)
                   e ≤ diagEnergy d u ∧ diagEnergy d u ≤ 3 * e) :
    Compatible ops d G.lap := by
  have lower (i : Fin n) : G.energy (run (transposed ops) (Pi.single i 1)) ≤ d i := by
    simpa [diagEnergy,Pi.single_apply] using (bounds (Pi.single i 1)).1
  refine ⟨fun i => (G.energy_nonneg _).trans (lower i),?_,bounds⟩
  intro x i hz
  have null := G.lap_zero_of_energy (le_antisymm ((lower i).trans_eq hz) (G.energy_nonneg _))
  have pair := adjoint ops (G.lap *ᵥ x) (Pi.single i 1)
  rw [dotProduct_single,mul_one,dotProduct_comm (G.lap *ᵥ x),dotProduct_mulVec,
    ← mulVec_transpose,G.lap_symm,null,zero_dotProduct] at pair
  exact pair

theorem relative_of_compatible {ops : List (Edit n)} {d b : Vec n}
    (h : Compatible ops d G.lap) (v : ℕ → Vec n) (init : v 0 = 0)
    (next : ∀ k, v (k+1) = v k - run (transposed ops) (divide d (run ops (G.lap *ᵥ v k - b))))
    (p : ℕ) : G.Relative b (v (4*p)) ((2:ℝ)^p)⁻¹ := by
  intro x sol
  have estimate := h.accuracy G.lap_symm v init next sol p
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rw [seminorm_sq,mul_pow,Real.sq_sqrt (G.energy_nonneg x),← inv_pow,← one_div]
  exact estimate

end
end GraphAlgorithms.Graph
