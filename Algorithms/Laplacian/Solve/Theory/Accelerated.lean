import Algorithms.Laplacian.Concentration.Theory.Singular
import Algorithms.Laplacian.Solve.Theory.Singular
import Algorithms.Laplacian.Elimination.Theory.Incidence.Risk
import Algorithms.Solvers.Chebyshev.Theory.Factor

/-! Use a single random factor for any number of Chebyshev solves.
All directions are accurate on the same event. -/
namespace GraphAlgorithms.Elim.Accelerated
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
noncomputable section
variable {n m K : ℕ} {G : Graph n m}

def iterations (p : ℕ) := (9 * (p + 1) + 16) / 17

/-- The factor uses the doubled diagonal for which the preconditioned
spectral interval is [1/3,1]. -/
def query (G : Graph n m) (z : Store (n+1)) (p : ℕ) (b : Vec n) :=
  Chebyshev.solve G.lap.mulVecLin
    (action (z.ops.filterMap project) (fun i => 2*z.diag i.succ)) b 0
    (1/3:ℝ) 1 (iterations p)

theorem accurate {z : Store (n+1)} (ok : Spectral G (1/2) z) (p : ℕ) (b : Vec n) :
    G.Relative b (query G z p b) ((1/2)^p) := by
  have good : Compatible (z.ops.filterMap project) (fun i => 2*z.diag i.succ) G.lap := by
    apply G.compatible_of_bounds
    intro x
    have eq : diagEnergy (fun i : Fin n => 2*z.diag i.succ) x =
        2 * diagEnergy (fun i => z.diag i.succ) x := by
      simp only [diagEnergy, Finset.mul_sum, mul_assoc]
    obtain ⟨lo,hi⟩ := abs_le.mp (ok x)
    dsimp only
    rw [eq]
    constructor <;> linarith only [lo, hi]
  intro x sol
  have count : 9 * (p + 1) ≤ 17 * iterations p := by unfold iterations; omega
  have estimate := good.accelerated G.lap_symm 0 sol count
  rw [zero_sub, show quad G.lap (-x) = quad G.lap x by simp [quad, Matrix.mulVec_neg]] at estimate
  exact estimate

/-- A continuation may choose its queries after seeing the factor. Charge
the entire factor failure probability once, regardless of the query count. -/
theorem reuse (G : Graph n m) (hk : 0 < K) (f : Store (n+1) → ℝ) {δ : ℝ}
    (nn : 0 ≤ δ) (one : ∀ z, f z ≤ 1)
    (good : ∀ z, (∀ p b, G.Relative b (query G z p b) ((1/2)^p)) → f z ≤ δ) :
    Elim.run (active n) (lapStart G _ (logCopies_pos n K)) f ≤ 1/K + δ := by
  have bound := lap_spectral G (by norm_num : (0:ℝ) < 1/2) le_rfl (logCopies_pos n K)
    hk (by unfold logCopies; push_cast; apply le_of_eq; ring)
  refine le_trans ?_ (add_le_add bound (le_refl _))
  rw [← run_const (active n) (lapStart G _ (logCopies_pos n K)) δ, ← run_add]
  apply run_mono
  intro z _
  by_cases ok : Spectral G (1/2) z
  · rw [failureIndicator, ite_eq_left ok, zero_add]
    exact good z (accurate ok)
  rw [failureIndicator, ite_eq_right ok]
  exact (one z).trans (le_add_of_nonneg_right nn)

end
end GraphAlgorithms.Elim.Accelerated
