import AlgorithmMath.Graph.Core.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Local algebra for Kyng and Sachdeva's CliqueSample (arXiv:1605.02353,
Algorithm 2). Indices stand for incident edge copies, so parallel edges
are allowed. Equal endpoint potentials give zero contribution. -/
namespace GraphAlgorithms.CliqueSample
noncomputable section
open MatrixAlgorithms (Vec)
open Finset
variable {k : ℕ} (w x : Vec k)

def total := ∑ i, w i
def mean := (∑ i, w i * x i) / total w
def star (t : ℝ) := ∑ i, w i * (t - x i)^2
def clique := (∑ i, ∑ j, w i * w j * (x i - x j)^2) / (2 * total w)

/-- One weight-proportional draw and one uniform draw. -/
def mass (i _j : Fin k) := w i / total w / k

def sample (i j : Fin k) := w i * w j / (w i + w j) * (x i - x j)^2

theorem total_pos (hk : 0 < k) (hw : ∀ i, 0 < w i) : 0 < total w :=
  sum_pos (fun i _ => hw i) ⟨⟨0,hk⟩,mem_univ _⟩

theorem distribution (hk : 0 < k) (hw : ∀ i, 0 < w i) :
    (∀ i j, 0 ≤ mass w i j) ∧ (∑ i, ∑ j, mass w i j) = 1 := by
  have ht := total_pos w hk hw
  constructor
  · intro i j
    unfold mass
    have := hw i
    positivity
  · simp only [mass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      div_eq_mul_inv, ← sum_mul]
    unfold total at *
    field_simp

private theorem moments (t : ℝ) :
    star w x t = total w * t^2 - 2 * t * (∑ i, w i * x i) + ∑ i, w i * x i^2 := by
  unfold star total
  rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Completing the square gives the exact Schur complement energy.
Setting the eliminated coordinate to the weighted mean minimizes it. -/
theorem eliminate (ht : 0 < total w) (t : ℝ) :
    star w x t = total w * (t - mean w x)^2 + clique w x := by
  have num : (∑ i, ∑ j, w i * w j * (x i - x j)^2) =
      2 * total w * (∑ i, w i * x i^2) - 2 * (∑ i, w i * x i)^2 := by
    calc
      _ = ∑ i, w i * star w x (x i) := by simp only [star, mul_sum, mul_assoc]
      _ = ∑ i, (total w * (w i * x i^2) - 2 * (∑ j, w j * x j) * (w i * x i) +
            w i * (∑ j, w j * x j^2)) := by
        apply sum_congr rfl
        intro i _
        rw [moments]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
        unfold total
        ring
  rw [moments, mean, clique, num]
  field_simp
  ring

/-- The k draws give exactly the clique cost in expectation. This is a
finite expectation identity, independent of any implementation of sampling. -/
theorem unbiased (hk : 0 < k) (hw : ∀ i, 0 < w i) :
    (k : ℝ) * ∑ i, ∑ j, mass w i j * sample w x i j = clique w x := by
  have ht := total_pos w hk hw
  let f := fun i j => mass w i j * sample w x i j
  have swap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [clique, eq_div_iff (by positivity)]
  change (k : ℝ) * (∑ i, ∑ j, f i j) * (2 * total w) = _
  calc
    _ = (k : ℝ) * total w * ((∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i) := by rw [swap]; ring
    _ = _ := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro j _
      have hij := add_pos (hw i) (hw j)
      simp only [f, mass, sample, add_comm (w j) (w i)]
      field_simp
      ring

theorem sample_le (hw : ∀ i, 0 < w i) (i j : Fin k) (t : ℝ) :
    sample w x i j ≤ w i * (t - x i)^2 + w j * (t - x j)^2 := by
  rw [sample, div_mul_eq_mul_div, div_le_iff₀ (add_pos (hw i) (hw j))]
  linarith only [sq_nonneg (w i * (t-x i) + w j * (t-x j))]

end
end GraphAlgorithms.CliqueSample
