import Algorithms.Laplacian.Schur.Theory.Basic
import Algorithms.Laplacian.Sampling.Clique.Theory.Sample

/-! A pivot in the matrix model and its replacement by sampled edges.
The incident list can contain parallel copies with different weights. -/
namespace GraphAlgorithms.Schur
noncomputable section
open MatrixAlgorithms (Vec)
open Matrix Finset MatrixAlgorithms.SparseFactor CliqueSample
variable {n r : ℕ} {A : Mat n} {k : Fin n}

theorem schur_energy (h : Network A) (k : Fin n) (x : Vec n) :
    quad (schur A k) x = quad A x - ((A *ᵥ x) k)^2 / A k k := by
  have row (i : Fin n) : (schur A k *ᵥ x) i =
      (A *ᵥ x) i - A i k / A k k * (A *ᵥ x) k := by
    simp only [mulVec,dotProduct,schur,of_apply,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  have cross (i : Fin n) : x i * (A i k / A k k * (A *ᵥ x) k) =
      ((A *ᵥ x) k / A k k) * (A k i * x i) := by rw [h.symm i k]; ring
  simp only [quad, dotProduct, row, mul_sub, sum_sub_distrib, cross, ← mul_sum]
  change _ - ((A *ᵥ x) k / A k k) * (A *ᵥ x) k = _
  ring

/-- At a pivot with no edge to ground, subtracting its star and inserting
the clique has precisely the quadratic form of the padded Schur complement. -/
theorem replace_star (h : Network A) (hz : shift A k = 0)
    (j : Fin r → Fin n) (w : Vec r) (hr : 0 < r) (hw : ∀ e, 0 < w e)
    (listed : ∀ i, weight A k i = ∑ e, if j e = i then w e else 0) (x : Vec n) :
    quad (schur A k) x = quad A x - star w (x ∘ j) (x k) + clique w (x ∘ j) := by
  have gather (g : Vec n) : ∑ i, weight A k i * g i = ∑ e, w e * g (j e) := by
    simp only [listed,sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have totalEq : total w = A k k := by
    simpa [weight_sum,hz,total] using (gather (fun _ => 1)).symm
  have entry (i : Fin n) : A k i = (if k = i then A k k else 0) - weight A k i := by
    by_cases e : k = i <;> simp [weight,e]
  have act : (A *ᵥ x) k = A k k * x k - ∑ e, w e * (x ∘ j) e := by
    calc
      _ = ∑ i, ((if k = i then A k k else 0) * x i - weight A k i * x i) :=
        sum_congr rfl fun i _ => by rw [← sub_mul, ← entry]
      _ = _ := by simp [sum_sub_distrib,ite_mul,gather]
  have pos := total_pos w hr hw
  rw [schur_energy h, act, eliminate w (x ∘ j) pos, mean, ← totalEq]
  field_simp
  ring

/-- The expectation for r draws, measured against the actual matrix update. -/
theorem sampled_schur (h : Network A) (hz : shift A k = 0)
    (j : Fin r → Fin n) (w : Vec r) (hr : 0 < r) (hw : ∀ e, 0 < w e)
    (listed : ∀ i, weight A k i = ∑ e, if j e = i then w e else 0) (x : Vec n) :
    quad (schur A k) x = quad A x - star w (x ∘ j) (x k) +
      (r : ℝ) * ∑ a, ∑ b, mass w a b * sample w (x ∘ j) a b := by
  rw [unbiased w (x ∘ j) hr hw]
  exact replace_star h hz j w hr hw listed x

end
end GraphAlgorithms.Schur
