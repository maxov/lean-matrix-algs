module

public import Algorithms.Solvers.Ellipsoid.Theory.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One central cut with an inexact direction. The factor contracts
along the cut and expands slightly in orthogonal directions. The
determinant controls progress without any volume computation. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix
variable {d : ℕ}

/-- The change of coordinates in the current unit ball. -/
def shape {K : Type} [Field K] (η : K) (g : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  (1 + 4*η^2) • (1 : Matrix (Fin d) (Fin d) K) - (η/2) • vecMulVec g g

noncomputable section
variable {g x : Fin d → ℝ} {η : ℝ}

private theorem shift_bound {p q : ℝ} (pos : 0 < η) (small : η ≤ 1/128)
    (hp : p ≤ 1) (lo : -1 ≤ q) (hi : q ≤ η) :
    let a := 1 + 4*η^2
    let b := a - η/2*p
    0 < b ∧ ∃ t, 0 ≤ t ∧ t ≤ 2*η ∧ b*t = a*η + η/2*q := by
  intro a b
  have lower : 3/4 ≤ b := by
    unfold b a
    nlinarith [mul_le_mul_of_nonneg_left hp pos.le]
  have bp : 0 < b := by linarith
  have A : 1 ≤ a := by unfold a; nlinarith
  have A' : a ≤ 4/3 := by unfold a; nlinarith
  refine ⟨bp,(a*η + η/2*q)/b,(div_nonneg ?_ bp.le), (div_le_iff₀ bp).mpr ?_,
    mul_div_cancel₀ _ bp.ne'⟩
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right lower pos.le]

private theorem shifted_norm (hx : x ⬝ᵥ x ≤ 1) (hp : g ⬝ᵥ g ≤ 1) (hi : g ⬝ᵥ x ≤ η)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2*η) :
    (x+t • g) ⬝ᵥ (x+t • g) ≤ (1+4*η^2)^2 := by
  have pos : 0 ≤ η := by linarith
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x g]
  have small := mul_le_mul_of_nonneg_left hi ht
  have sq := mul_le_mul_of_nonneg_left hp (sq_nonneg t)
  nlinarith [sq_nonneg (η^2),mul_le_mul_of_nonneg_right ht' pos]

private theorem act (g y : Fin d → ℝ) (η : ℝ) :
    shape η g *ᵥ y = (1+4*η^2) • y - (η/2 * (g ⬝ᵥ y)) • g := by
  rw [shape,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,vecMulVec_mulVec]
  ext i
  simp [mul_comm,mul_assoc]

/-- Any point in the unit ball satisfying the rounded cut retains a
preimage in the new unit ball. -/
theorem retain (pos : 0 < η) (small : η ≤ 1/128) (hx : x ⬝ᵥ x ≤ 1)
    (hp : g ⬝ᵥ g ≤ 1) (hi : g ⬝ᵥ x ≤ η) :
    ∃ y, y ⬝ᵥ y ≤ 1 ∧ shape η g *ᵥ y = x + η • g := by
  have nn : 0 ≤ (g+x) ⬝ᵥ (g+x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm x g] at nn
  have lo : -1 ≤ g ⬝ᵥ x := by linarith
  obtain ⟨_,t,ht,ht',eq⟩ := shift_bound pos small hp lo hi
  let a := 1+4*η^2
  have ap : 0 < a := by unfold a; positivity
  refine ⟨a⁻¹ • (x+t • g),?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      inv_mul_le_iff₀ ap,inv_mul_le_iff₀ ap,mul_one,←sq]
    exact shifted_norm hx hp hi ht ht'
  · rw [act,smul_inv_smul₀ ap.ne',dotProduct_smul,dotProduct_add,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,add_sub_assoc,←sub_smul]
    congr 2
    field_simp
    change (a - η/2 * (g ⬝ᵥ g)) * t = a*η + η/2 * (g ⬝ᵥ x) at eq
    linarith

private theorem determinant (g : Fin d → ℝ) (η : ℝ) :
    let a := 1+4*η^2
    (shape η g).det = a^d * (1-η/2 * (g ⬝ᵥ g) / a) := by
  intro a
  have ap : 0 < a := by unfold a; positivity
  have factor : shape η g = a • (1 + vecMulVec ((-(η/2)/a) • g) g) := by
    rw [smul_add,smul_vecMulVec,smul_smul,mul_div_cancel₀ _ ap.ne',neg_smul,←sub_eq_add_neg]
    rfl
  rw [factor,det_smul,Fintype.card_fin,vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]
  ring

/-- Multiplication by the factor of a rounded central cut has positive
determinant and decreases the log determinant by at least 3*η/8. -/
theorem contraction (pos : 0 < η) (small : η ≤ 1/128) (scale : d*η = 1/128)
    (lo : 63/64 ≤ g ⬝ᵥ g) (hi : g ⬝ᵥ g ≤ 1) :
    0 < (shape η g).det ∧ Real.log (shape η g).det ≤ -(3*η/8) := by
  let a := 1+4*η^2
  have low : 1 ≤ a := by unfold a; nlinarith
  have high : a ≤ 9/8 := by unfold a; nlinarith
  have ap : 0 < a := by linarith
  let s := η/2 * (g ⬝ᵥ g) / a
  have s1 : s < 1 := by unfold s; rw [div_lt_iff₀ ap]; nlinarith
  have s2 : 13*η/32 ≤ s := by unfold s; rw [le_div_iff₀ ap]; nlinarith
  have sp := sub_pos.mpr s1
  have dp : 0 < a^d := by positivity
  rw [determinant]
  change 0 < a^d * (1-s) ∧ Real.log (a^d * (1-s)) ≤ -(3*η/8)
  refine ⟨mul_pos dp sp,?_⟩
  rw [Real.log_mul dp.ne' sp.ne',Real.log_pow]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ap)
    (Nat.cast_nonneg (α := ℝ) d)
  have eq : (d:ℝ)*(a-1) = η/32 := by
    unfold a
    linarith only [congrArg (fun x : ℝ => x * η) scale]
  linarith [Real.log_le_sub_one_of_pos sp]

end
end MatrixAlgorithms.Ellipsoid
