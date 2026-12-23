module

public import Algorithms.Solvers.Ellipsoid.Theory.Grid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A retained ball supplies a lower bound on the determinant. Two
preimages per axis suffice. This argument needs no volume formula. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix
variable {d : ℕ} {e : State d} {v : Fin d → ℝ} {ρ : ℝ}

private theorem axis (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → e.Contains x)
    (j : Fin d) : ∃ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) ∧
      e.linear *ᵥ u = ρ • Pi.single j 1 := by
  let z : Fin d → ℝ := ρ • Pi.single j 1
  have eq : z ⬝ᵥ z = ρ^2 := by
    unfold z
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      single_one_dotProduct,Pi.single_eq_same,mul_one,sq]
  obtain ⟨a,ha,p⟩ := inside (v+z) (by rw [add_sub_cancel_left,eq])
  obtain ⟨b,hb,q⟩ := inside (v-z) (by
    rw [sub_right_comm,sub_self,zero_sub,neg_dotProduct,dotProduct_neg,neg_neg,eq])
  refine ⟨(1/2:ℝ) • (a-b),fun i => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,Pi.sub_apply,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [abs_sub (a i) (b i),coord_le ha i,coord_le hb i]
  · rw [mulVec_smul,mulVec_sub,←add_sub_add_left_eq_sub _ _ (embed e.center),←p,←q]
    change (1/2:ℝ) • (v+z-(v-z)) = z
    ext
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
    ring

theorem State.det_lower (pos : 0 < e.linear.det)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → e.Contains x) :
    ρ^d ≤ (d.factorial:ℝ) * e.linear.det := by
  choose u bound eq using axis inside
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => u j i
  have prod : e.linear * U = ρ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply ext_of_mulVec_single
    intro j
    rw [←mulVec_mulVec,mulVec_single_one,smul_mulVec,one_mulVec]
    exact eq j
  have h : |U.det| ≤ (d.factorial:ℝ) := by
    simpa only [AbsoluteValue.abs_apply,Fintype.card_fin,nsmul_eq_mul,one_pow,mul_one] using
      Matrix.det_le (A := U) (abv := AbsoluteValue.abs) (x := 1) (fun i j => bound j i)
  have val := congrArg Matrix.det prod
  rw [det_mul,det_smul,Fintype.card_fin,det_one,mul_one] at val
  rw [←val,mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) pos.le

theorem State.log_lower (hd : 0 < d) (pos : 0 < e.linear.det) (rp : 0 < ρ)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → e.Contains x) :
    (d:ℝ) * Real.log ρ ≤ (d:ℝ) * d + Real.log e.linear.det := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have fact : (d.factorial:ℝ) ≤ (d:ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  have h := (State.det_lower pos inside).trans (mul_le_mul_of_nonneg_right fact pos.le)
  have le := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) pos.ne',Real.log_pow,Real.log_pow] at le
  exact le.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos dp).trans (sub_le_self _ zero_le_one)) dp.le) _)

end MatrixAlgorithms.Ellipsoid
