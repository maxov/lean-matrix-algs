import Algorithms.Solvers.Ellipsoid.Theory.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine linear matrix inequalities

Use rational data for execution and real decision variables for comparison.
A negative test vector at a rational center separates it from every real
feasible point. Even an identically false constant inequality is allowed.
-/
namespace MatrixAlgorithms.SDP
open Matrix Ellipsoid

abbrev Block (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

structure Pencil (d n : ℕ) where
  base : Block n ℚ
  coeff : Fin d → Block n ℚ
  base_symm : baseᵀ = base
  coeff_symm : ∀ i, (coeff i)ᵀ = coeff i

namespace Pencil
variable {d n : ℕ} (P : Pencil d n)

def eval (x : Fin d → ℚ) : Block n ℚ :=
  P.base + ∑ i, x i • P.coeff i

theorem eval_symm (x : Fin d → ℚ) : (P.eval x)ᵀ = P.eval x := by
  simp [eval,transpose_sum,P.base_symm,P.coeff_symm]

def test (v : Fin n → ℚ) : Fin d → ℚ := fun i => v ⬝ᵥ P.coeff i *ᵥ v

def cut (v : Fin n → ℚ) : Fin d → ℚ := -P.test v

noncomputable section

def value (x : Fin d → ℝ) : Block n ℝ :=
  P.base.map (Rat.castHom ℝ) + ∑ i, x i • (P.coeff i).map (Rat.castHom ℝ)

def Feasible (x : Fin d → ℝ) := (P.value x).PosSemidef

theorem value_embed (z : Fin d → ℚ) :
    P.value (embed z) = (P.eval z).map (Rat.castHom ℝ) := by
  ext
  simp [value,eval,Matrix.sum_apply,embed]

theorem value_symm (x : Fin d → ℝ) : (P.value x)ᵀ = P.value x := by
  simp [value,transpose_sum,← Matrix.transpose_map,P.base_symm,P.coeff_symm]

theorem test_value (x : Fin d → ℝ) (v : Fin n → ℚ) :
    embed v ⬝ᵥ P.value x *ᵥ embed v =
      (↑(v ⬝ᵥ P.base *ᵥ v) : ℝ) + embed (P.test v) ⬝ᵥ x := by
  rw [value,add_mulVec,dotProduct_add,sum_mulVec,dotProduct_sum,embed_dot,embed_mulVec]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_comm]
  simp [test,embed,mulVec,dotProduct]

theorem cut_valid (c : Fin d → ℚ) (v : Fin n → ℚ)
    (neg : v ⬝ᵥ P.eval c *ᵥ v < 0) {x : Fin d → ℝ} (hx : P.Feasible x) :
    P.cut v ≠ 0 ∧ embed (P.cut v) ⬝ᵥ (x - embed c) ≤ 0 := by
  have pos : 0 ≤ embed v ⬝ᵥ P.value x *ᵥ embed v := by
    simpa using (show (P.value x).PosSemidef from hx).dotProduct_mulVec_nonneg (embed v)
  have bad : embed v ⬝ᵥ P.value (embed c) *ᵥ embed v < 0 := by
    rw [value_embed,← embed_mulVec,← embed_dot]
    exact_mod_cast neg
  rw [test_value] at bad pos
  have e : embed (P.cut v) = -embed (P.test v) := by ext; simp [embed,cut]
  have h : embed (P.cut v) ⬝ᵥ (x - embed c) < 0 := by
    rw [e,neg_dotProduct,dotProduct_sub]
    linarith
  exact ⟨fun z => by simp [z,show embed (0 : Fin d → ℚ) = 0 by ext; simp [embed]] at h,h.le⟩

end
end Pencil
end MatrixAlgorithms.SDP
