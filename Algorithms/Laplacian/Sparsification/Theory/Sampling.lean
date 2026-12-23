import Algorithms.Laplacian.Concentration.Theory.Independent
import Algorithms.Laplacian.Resistance.Theory.Leverage
import Algorithms.Graph.Basic.Theory.Approximation

/-!
# Spectral sparsification by edge sampling

Each sampled edge retains its orientation and receives the inverse-probability
weight of Spielman and Srivastava (https://arxiv.org/abs/0803.0929).
Multiplicity is represented directly in the output. The m by m matrices
below occur only in the proof. No inverse graph matrix is an input to the sampler.
-/

namespace GraphAlgorithms.Graph.Sparsification
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open Matrix Finset Resistance Schur Elim.MGF RAMLib.Random
noncomputable section
variable {n m k : ℕ} {G : Graph n m} {μ : Vec m} {t ε : ℝ}

/-- The output contains exactly one record per draw. -/
def sample (G : Graph n m) (μ : Vec m) (nn : ∀ e, 0 ≤ μ e) (w : Fin k → Fin m) :
    Graph n k where
  src j := G.src (w j)
  dst j := G.dst (w j)
  weight j := G.weight (w j) / (k * μ (w j))
  nonneg _ := div_nonneg (G.nonneg _) (mul_nonneg (Nat.cast_nonneg _) (nn _))

private def atom (h : G.PositiveConnected) (μ : Vec m) (k : ℕ) (e : Fin m) : Mat m :=
  let z := feature h (G.src e) (G.dst e)
  (G.weight e / (k * μ e)) • vecMulVec z z

private theorem symmetric (h : G.PositiveConnected) (e : Fin m) :
    (atom h μ k e).IsHermitian := by
  apply sym_smul
  simp [IsHermitian]

private theorem test (h : G.PositiveConnected) (e : Fin m) (x : Vec m) :
    quad (atom h μ k e) x =
      G.weight e / (k * μ e) * (feature h (G.src e) (G.dst e) ⬝ᵥ x)^2 := by
  let z := feature h (G.src e) (G.dst e)
  have eq : vecMulVec z z *ᵥ x = (z ⬝ᵥ x) • z := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      sum_mul]
    exact sum_congr rfl fun j _ => by ring
  unfold atom
  rw [quad_smul, quad, eq, dotProduct_smul, smul_eq_mul, dotProduct_comm x z, sq]

private theorem cauchy (h : G.PositiveConnected) (e : Fin m) (x : Vec m) :
    (feature h (G.src e) (G.dst e) ⬝ᵥ x)^2 ≤
      value h (G.src e) (G.dst e) * (x ⬝ᵥ x) := by
  rw [← feature_energy]
  simpa only [dotProduct, SC.energy, sq] using
    sum_mul_sq_le_sq_mul_sq univ (feature h (G.src e) (G.dst e)) x

private theorem light (h : G.PositiveConnected) (nn : ∀ e, 0 ≤ μ e) (ht : 0 < t)
    (budget : ∀ e, 16*t*(G.weight e * value h (G.src e) (G.dst e)) ≤ ε^2 * (k * μ e))
    (e : Fin m) : Band (ε^2 / (16*t)) (atom h μ k e) := by
  intro x
  rw [test]
  have c := div_nonneg (G.nonneg e) (mul_nonneg (Nat.cast_nonneg k) (nn e))
  refine ⟨mul_nonneg c (sq_nonneg _), (mul_le_mul_of_nonneg_left (cauchy h e x) c).trans ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nn _)
  rcases (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (nn e)).eq_or_lt with z|pos
  · rw [← z, div_zero, zero_mul]
    positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ pos (by positivity), mul_comm _ (16*t)]
  exact budget e

private theorem expected (h : G.PositiveConnected) (nn : ∀ e, 0 ≤ μ e) (ht : 0 < t)
    (hk : 0 < k)
    (budget : ∀ e, 16*t*(G.weight e * value h (G.src e) (G.dst e)) ≤ ε^2 * (k * μ e))
    (x : Vec m) :
    k * quad (meanMat μ (atom h μ k)) x =
      ∑ e, G.weight e * (feature h (G.src e) (G.dst e) ⬝ᵥ x)^2 := by
  rw [← mean_quad, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [test]
  rcases (nn e).eq_or_lt with z|pos
  · rw [← z, zero_mul, mul_zero]
    have b := budget e
    rw [← z, mul_zero, mul_zero] at b
    have zero := nonpos_of_mul_nonpos_right b (by positivity : 0 < 16*t)
    exact le_antisymm (mul_nonneg (G.nonneg e) (sq_nonneg _))
      ((mul_le_mul_of_nonneg_left (cauchy h e x) (G.nonneg e)).trans
        (by rw [← mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg zero (norm_nn x)))
  field_simp

/-- The mass of each edge need only dominate its leverage times
16t/(kε²). Loops and zero-weight edges may have zero mass. -/
theorem spectral (h : G.PositiveConnected) (nn : ∀ e, 0 ≤ μ e) (total : ∑ e, μ e = 1)
    (ht : 0 < t) (he : 0 < ε) (small : ε ≤ 1/2) (hk : 0 < k)
    (budget : ∀ e, 16*t*(G.weight e * value h (G.src e) (G.dst e)) ≤ ε^2 * (k * μ e)) :
    Batch.law μ k (fun w => miss (G.Sparsifies (sample G μ nn w) k ε)) ≤
      2 * m / Real.exp t := by
  have mean (x : Vec m) := expected h nn ht hk budget x
  refine le_trans ?_ (independent_tail nn total (symmetric h) ht he small
    (light h nn ht budget) (fun x => (mean x).trans_le (projector_le h x)))
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => nn _)
  simp only [miss]
  split
  · split <;> norm_num
  next bad =>
    split
    · next good =>
      exfalso
      refine bad ⟨le_rfl, fun x => ?_⟩
      have g := good (gradient G (roots G) x)
      rw [mean, projector_gradient, gradient_dot] at g
      simp only [test, feature_gradient, Graph.energy] at g
      rw [energy_eq (sample G μ nn w)]
      simp only [sample, Graph.energy]
      exact ⟨by linarith [(abs_le.mp g).1], by linarith [(abs_le.mp g).2]⟩
    exact le_rfl

end
end GraphAlgorithms.Graph.Sparsification
