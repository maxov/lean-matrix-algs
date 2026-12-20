import GraphAlgorithms.Banked.Graph
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! The resolvent as an exact, nonnegative, symmetric stochastic matrix.
All graphs here carry jump rates in the weight field. The rates can
vanish, and neither connectivity nor positive degrees are required. -/
namespace RealRAM.Electrical
open Matrix Finset
noncomputable section

variable {n m : ℕ} (G : Graph n m)

theorem shift_unit : IsUnit (1 + G.lap).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  have h : (1 + G.lap) *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
  have hd := congrArg (dotProduct (x-y)) h
  rw [add_mulVec, one_mulVec, dotProduct_add, dotProduct_zero] at hd
  have hh := G.energy_nonneg (x-y)
  unfold Graph.energy at hh
  have hpos : 0 ≤ dotProduct (x-y) (x-y) := sum_nonneg fun _ _ => mul_self_nonneg _
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  linarith

/-- The resolvent P. Its entries are specifications, never required as RAM inputs. -/
def P : Matrix (Fin n) (Fin n) ℝ := (1 + G.lap)⁻¹

theorem solve (x : Vec n) : (1 + G.lap) *ᵥ (P G *ᵥ x) = x := by
  rw [mulVec_mulVec, P, Matrix.mul_nonsing_inv _ (shift_unit G), one_mulVec]

theorem unique {x y : Vec n} (h : (1 + G.lap) *ᵥ y = x) : y = P G *ᵥ x := by
  rw [← h, mulVec_mulVec, P, Matrix.nonsing_inv_mul _ (shift_unit G), one_mulVec]

theorem lap_symm : G.lapᵀ = G.lap := by
  rw [Graph.lap, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose,
    Matrix.mul_assoc]

theorem symmetric : (P G)ᵀ = P G := by
  rw [P, Matrix.transpose_nonsing_inv, transpose_add, transpose_one, lap_symm]

theorem preserves_constants : P G *ᵥ (1 : Vec n) = 1 := by
  symm
  apply unique
  have h : G.flux 1 = 0 := by ext i; simp [Graph.flux]
  rw [add_mulVec, one_mulVec, G.lap_apply, h, mulVec_zero, add_zero]

theorem row_sum (i : Fin n) : ∑ j, P G i j = 1 := by
  simpa [mulVec, dotProduct] using congrFun (preserves_constants G) i

/-- At a minimum all edge contributions to the Laplacian are nonpositive. -/
theorem minimum_principle (y : Vec n) (i : Fin n) (h : ∀ j, y i ≤ y j) :
    (G.lap *ᵥ y) i ≤ 0 := by
  rw [G.lap_apply, G.transpose_apply, Pi.add_apply]
  apply add_nonpos
  · apply sum_nonpos
    intro e _
    split_ifs with he
    · rw [Graph.flux, ← he]
      exact mul_nonpos_of_nonneg_of_nonpos (G.nonneg e) (sub_nonpos.mpr (h _))
    · exact le_rfl
  · apply sum_nonpos
    intro e _
    split_ifs with he
    · rw [Pi.neg_apply, Graph.flux, ← he]
      exact neg_nonpos.mpr (mul_nonneg (G.nonneg e) (sub_nonneg.mpr (h _)))
    · exact le_rfl

theorem preserves_nonneg (x : Vec n) (hx : 0 ≤ x) : 0 ≤ P G *ᵥ x := by
  intro i
  obtain ⟨j, _, hj⟩ := exists_min_image univ (P G *ᵥ x) ⟨i, mem_univ _⟩
  have hmin := minimum_principle G _ j (fun k => hj k (mem_univ _))
  have eq := congrFun (solve G x) j
  rw [add_mulVec, one_mulVec, Pi.add_apply] at eq
  change (0 : ℝ) ≤ (P G *ᵥ x) i
  apply le_trans _ (hj i (mem_univ _))
  have h : (0 : ℝ) ≤ x j := hx j
  linarith

theorem nonneg (i j : Fin n) : 0 ≤ P G i j := by
  have hx : (0 : Vec n) ≤ Pi.single j 1 := by
    intro k
    simp [Pi.single_apply]
    split <;> simp
  simpa [mulVec, dotProduct, Pi.single_apply, mul_ite] using
    preserves_nonneg G _ hx i

end
end RealRAM.Electrical
