import Applications.Cut.Nonuniform.Relaxation.Theory.Tolerance
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A bounded Gram representation for near-optimal competitors.
Entrywise exponentiation preserves positivity by the Schur product
theorem. This construction is used only in the real comparison proof. -/
noncomputable section
namespace SC.Solver
open Matrix
variable {V : Type}

private theorem entry_pow {M : Matrix V V ℝ} (h : M.PosSemidef) (k : ℕ) :
    (Matrix.of fun i j => M i j ^ k).PosSemidef := by
  induction k with
  | zero =>
    have z := posSemidef_vecMulVec_self_star (fun _ : V => (1 : ℝ))
    simpa [vecMulVec] using z
  | succ k ih =>
    simp only [pow_succ]
    exact ih.hadamard h

theorem entry_exp {M : Matrix V V ℝ} (h : M.PosSemidef) :
    (M.map Real.exp).PosSemidef := by
  let f (k : ℕ) := ((k.factorial:ℝ)⁻¹) • Matrix.of (fun i j => M i j ^ k)
  have sum : HasSum f (M.map Real.exp) := by
    apply Matrix.hasSum_iff.mpr
    intro i j
    simpa [f,Real.exp_eq_exp_ℝ,div_eq_mul_inv,mul_comm] using
      NormedSpace.expSeries_div_hasSum_exp (M i j)
  exact _root_.PosSemidef.of_hasSum sum fun k => (entry_pow h k).smul (by positivity)

def gaussian (L : ℝ) (Q : V → V → ℝ) (i j : V) :=
  L/2 * Real.exp (-(gramMetric Q i j / L))

def compress (L t : ℝ) := L * (1 - Real.exp (-(t/L)))

variable {L : ℝ} {Q : V → V → ℝ}

theorem gaussian_psd (h : (Matrix.of Q).PosSemidef) (hp : 0 < L) :
    (Matrix.of (gaussian L Q)).PosSemidef := by
  let v := fun i => Real.exp (-(Q i i / L))
  have a := posSemidef_vecMulVec_self_star v
  have b := entry_exp (h.smul (by positivity : (0:ℝ) ≤ 2/L))
  have eq : Matrix.of (gaussian L Q) = (L/2) •
      ((vecMulVec v (star v)).hadamard (((2/L) • Matrix.of Q).map Real.exp)) := by
    ext i j
    simp only [Matrix.of_apply,gaussian,Matrix.smul_apply,smul_eq_mul,Matrix.hadamard_apply,
      vecMulVec_apply,star_trivial,map_apply,v,←Real.exp_add,gramMetric]
    congr 2
    ring
  rw [eq]
  exact (a.hadamard b).smul (by positivity)

theorem gaussian_dist (L : ℝ) (Q : V → V → ℝ) (i j : V) :
    gramMetric (gaussian L Q) i j = compress L (gramMetric Q i j) := by
  have e (x) : gramMetric Q x x = 0 := by unfold gramMetric; ring
  rw [gramMetric,gaussian,gaussian,gaussian,e,e,zero_div,neg_zero,Real.exp_zero,compress]
  ring

theorem compress_mono (hp : 0 < L) : Monotone (compress L) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right h hp.le))) _) hp.le


theorem compress_le (hp : 0 < L) (t : ℝ) : compress L t ≤ t := by
  have a : 1 - Real.exp (-(t/L)) ≤ t/L := by linarith only [Real.add_one_le_exp (-(t/L))]
  exact (mul_le_mul_of_nonneg_left a hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem compress_lower (hp : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ compress L t + t^2/L := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t/L))
    (Real.exp_pos (-(t/L))).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  have a : t * Real.exp (-(t/L)) ≤ compress L t := by
    unfold compress
    field_simp at h
    linarith only [h]
  have b := mul_le_mul_of_nonneg_left (compress_le hp t) (div_nonneg ht hp.le)
  unfold compress at a b ⊢
  field_simp at b ⊢
  linarith only [b,mul_le_mul_of_nonneg_left a hp.le]

theorem compress_tri (hp : 0 < L) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : c ≤ a + b) : compress L c ≤ compress L a + compress L b := by
  have low (x : ℝ) (h : 0 ≤ x) : 0 ≤ 1 - Real.exp (-(x/L)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg h hp.le)))
  refine (compress_mono hp le).trans ?_
  rw [compress,compress,compress,add_div,neg_add,Real.exp_add]
  linarith only [mul_nonneg hp.le (mul_nonneg (low a ha) (low b hb))]

theorem gaussian_abs (hp : 0 < L) {i j : V} (h : 0 ≤ gramMetric Q i j) :
    |gaussian L Q i j| ≤ L/2 := by
  unfold gaussian
  rw [abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg h hp.le)))

end SC.Solver
