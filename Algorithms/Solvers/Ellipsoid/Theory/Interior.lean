module

public import Algorithms.Solvers.Ellipsoid.Theory.Grid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An ellipsoid containing a ball of radius ρ has determinant at least
ρ^d. Repeatedly lift unit vectors through the linear factor. The crude
entrywise determinant bound for the resulting matrices is independent
of the number of lifts, forcing the sharp bound for a single lift. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix
variable {d : ℕ} {e : State d} {v : Fin d → ℝ} {ρ : ℝ}

/-- The half difference of preimages cancels the possibly displaced center. -/
private theorem preimage (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → e.Contains x)
    {w : Fin d → ℝ} (hw : w ⬝ᵥ w ≤ 1) :
    ∃ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 ∧ e.linear *ᵥ u = ρ • w := by
  let z := ρ • w
  have le : z ⬝ᵥ z ≤ ρ^2 := by
    unfold z
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
    exact mul_le_of_le_one_right (sq_nonneg _) hw
  obtain ⟨a,ha,p⟩ := inside (v+z) (by rw [add_sub_cancel_left]; exact le)
  obtain ⟨b,hb,q⟩ := inside (v-z) (by
    rw [sub_right_comm,sub_self,zero_sub,neg_dotProduct,dotProduct_neg,neg_neg]; exact le)
  refine ⟨(1/2:ℝ) • (a-b),?_,?_⟩
  · have nn : 0 ≤ (a+b) ⬝ᵥ (a+b) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [add_dotProduct,dotProduct_add,dotProduct_add] at nn
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      sub_dotProduct,dotProduct_sub,dotProduct_sub]
    linarith only [nn,ha,hb]
  · rw [mulVec_smul,mulVec_sub,←add_sub_add_left_eq_sub _ _ (embed e.center),←p,←q]
    change (1/2:ℝ) • (v+z-(v-z)) = z
    ext
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
    ring

private theorem power_axis (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → e.Contains x)
    (k : ℕ) (j : Fin d) : ∃ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 ∧
      e.linear ^ k *ᵥ u = ρ^k • Pi.single j 1 := by
  induction k with
  | zero =>
    refine ⟨Pi.single j 1,?_,by rw [pow_zero,pow_zero,one_mulVec,one_smul]⟩
    rw [single_one_dotProduct,Pi.single_eq_same]
  | succ k ih =>
    obtain ⟨w,hw,eq⟩ := ih
    obtain ⟨u,hu,h⟩ := preimage inside hw
    exact ⟨u,hu,by rw [pow_succ,←mulVec_mulVec,h,mulVec_smul,eq,smul_smul,pow_succ' ρ]⟩

theorem State.det_lower (pos : 0 < e.linear.det)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → e.Contains x) :
    ρ^d ≤ e.linear.det := by
  by_contra! small
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (d.factorial : ℝ) ((one_lt_div pos).mpr small)
  rw [div_pow,lt_div_iff₀ (pow_pos pos _)] at hk
  choose u bound eq using power_axis inside k
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => u j i
  have prod : e.linear ^ k * U = ρ^k • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply ext_of_mulVec_single
    intro j
    rw [←mulVec_mulVec,mulVec_single_one,smul_mulVec,one_mulVec]
    exact eq j
  have cap : |U.det| ≤ (d.factorial:ℝ) := by
    simpa only [AbsoluteValue.abs_apply,Fintype.card_fin,nsmul_eq_mul,one_pow,mul_one] using
      Matrix.det_le (A := U) (abv := AbsoluteValue.abs) (x := 1) (fun i j => coord_le (bound j) i)
  have val := congrArg Matrix.det prod
  rw [det_mul,det_pow,det_smul,Fintype.card_fin,det_one,mul_one,pow_right_comm ρ] at val
  apply hk.not_ge
  rw [←val,mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans cap) (pow_pos pos _).le

theorem State.log_lower (pos : 0 < e.linear.det) (rp : 0 < ρ)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → e.Contains x) :
    (d:ℝ) * Real.log ρ ≤ Real.log e.linear.det := by
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos rp d) (State.det_lower pos inside)

end MatrixAlgorithms.Ellipsoid
