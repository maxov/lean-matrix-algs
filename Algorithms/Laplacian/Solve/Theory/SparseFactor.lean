import Algorithms.Graph.Basic.Theory.Simple
import Algorithms.Solvers.Factorization.Theory

/-! Shifted Laplacians and the factor supplied by degree domination. -/
namespace MatrixAlgorithms.SparseFactor
open GraphAlgorithms Matrix Finset
noncomputable section
variable {n m : ℕ}

def system (G : Graph n m) (d : Vec n) := diagonal d + G.lap

theorem system_energy (G : Graph n m) (d x : Vec n) :
    quad (system G d) x = diagEnergy d x + G.energy x := by
  rw [quad, system, add_mulVec, dotProduct_add, Graph.energy]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem system_symm (G : Graph n m) (d : Vec n) : (system G d)ᵀ = system G d := by
  rw [system, transpose_add, diagonal_transpose, Graph.lap_symm]

/-- A factor that needs no fill or sampling. It is good whenever each
diagonal shift dominates the incident weight at that vertex. -/
def localFactor (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) : Factor n :=
  ⟨[], fun i => d i + (G.degree i + G.degree i),
    fun i => add_pos_of_pos_of_nonneg (pos i) (add_nonneg (G.degree_nonneg i) (G.degree_nonneg i))⟩

theorem degree_energy (G : Graph n m) (x : Vec n) :
    diagEnergy G.degree x = ∑ e, G.weight e * (x (G.src e)^2 + x (G.dst e)^2) := by
  simp only [diagEnergy, Graph.degree, Pi.add_apply, Graph.gather, add_mul, sum_mul,
    ← sum_add_distrib]
  rw [sum_comm]
  simp [ite_mul, mul_add, sum_add_distrib]

theorem local_good (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (dom : ∀ i, G.degree i ≤ d i) : Good (localFactor G d pos) (system G d) := by
  intro x
  change quad (system G d) x ≤ _ ∧ _ ≤ 3 * quad (system G d) x
  have upper : G.energy x ≤ 2 * diagEnergy G.degree x := by
    rw [Graph.energy_eq, degree_energy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    linarith only [mul_nonneg (G.nonneg e) (sq_nonneg (x (G.src e) + x (G.dst e)))]
  have le : diagEnergy G.degree x ≤ diagEnergy d x :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (dom i) (sq_nonneg _)
  have diag : diagEnergy (localFactor G d pos).pivot x =
      diagEnergy d x + 2 * diagEnergy G.degree x := by
    simp [localFactor,diagEnergy,add_mul,sum_add_distrib,two_mul]
  rw [system_energy,diag]
  constructor <;> linarith [G.energy_nonneg x]

end
end MatrixAlgorithms.SparseFactor
