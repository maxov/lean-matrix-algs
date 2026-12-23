import Applications.Discrepancy.Curvature.Theory.Direction
import Applications.Discrepancy.Signing.Theory.State
import Applications.Discrepancy.Curvature.Theory.Combine
import Applications.Discrepancy.Signing.Theory.Compression

/-! # Selection of a tangent velocity from a feasible state -/

namespace MatrixDiscrepancy
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]
noncomputable section

theorem cap_moment {p : ℕ} {D : Matrix δ δ ℂ} (a : SpectralCap D p) (M : Matrix δ δ ℂ) :
    moment p (compMat a) M = (((8:ℝ) • (a.Q * M⁻¹ * a.Q)) ^ p).trace.re := by
  unfold moment compMat
  rw [conjTranspose_smul, star_trivial, a.hermQ.eq, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]

def velMap (X U : ι → Matrix δ δ ℂ) :
    ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (Matrix δ δ ℂ) where
  toFun v := ∑ i, (v.1 i • X i + v.2 i • U i)
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_add_add_comm _ _ _ _
  map_smul' a v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_add, smul_smul]

def trialJac (X U : ι → Matrix δ δ ℂ) (p : ℕ) (C : ι → Matrix δ δ ℂ)
    (M : Matrix δ δ ℂ) (x r : ι → ℝ) :
    ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := 2 * r i / (4 - x i ^ 2) * v.2 i +
      2 * x i * r i ^ 2 / (4 - x i ^ 2) ^ 2 * v.1 i - 25 * momentL p (C i) M (velMap X U v)
  map_add' v w := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    ring
  map_smul' a v := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    ring

omit [DecidableEq δ] [Fintype δ] in
lemma linear_smul_ineq {A U : Matrix δ δ ℂ} {L : Matrix δ δ ℂ →ₗ[ℝ] ℝ}
    {a b : ℝ} (hl : ∀ Y : Matrix δ δ ℂ, Y.PosSemidef → 0 ≤ L Y) (h : a • A ≤ b • U) :
    a * L A ≤ b * L U := by
  have hh := hl _ (Matrix.le_iff.mp h)
  rwa [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_nonneg] at hh

/-- The derivative of each slack vanishes on the chosen velocity. At the
same time the quadratic cost is at most one thirty-second of the weighted
squared length. This holds even when the Jacobian has dependent rows. -/
theorem select_direction [DecidableEq ι] [Nonempty ι] {p : ℕ} {B : ι → Matrix δ δ ℂ}
    {A : ∀ i, SpectralCap (B i) p} {K M : Matrix δ δ ℂ} {x r : ι → ℝ}
    (hp : 2 ≤ p) (hf : Feas A K x r M) (X U : ι → Matrix δ δ ℂ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (hQX : ∀ i, (A i).Q * X i = X i) (hQU : ∀ i, (A i).Q * U i = U i)
    (heq : ∀ i, (p:ℝ) • X i ^ 2 ≤ U i)
    (hbound : ∀ i, U i ≤ (4 / ((p:ℝ) * r i ^ 2)) • (1 : Matrix δ δ ℂ)) :
    let C := fun i => compMat (A i)
    let g := fun i => gap (A i) (x i) (r i) M
    let L := totL p C M g
    ∃ h u : ι → ℝ,
      let V := ∑ i, (h i • X i + u i • U i)
      let D := ∑ i, (1 + L (U i)) * (r i * (h i)^2 + 4 * (u i)^2 / r i)
      (∀ i, 25 * momentL p (C i) M V = 2 * r i / (4 - x i ^ 2) * u i +
           2 * x i * r i ^ 2 / (4 - x i ^ 2) ^ 2 * h i) ∧
      0 < D ∧ (p:ℝ) * L (V * M⁻¹ * V) ≤ D / 32 := by
  intro C g L
  have hpos : ∀ Y : Matrix δ δ ℂ, Y.PosSemidef → 0 ≤ L Y :=
    fun _ hY => totL_nonneg hf.pd hY
  have hslack (i : ι) : 25 * (1 + (((8:ℝ) • ((A i).Q * M⁻¹ * (A i).Q)) ^ p).trace.re)
      < r i ^ 2 / (4 - x i ^ 2) := by
    rw [← cap_moment]
    exact sub_pos.mp (hf.slack i)
  have axes (i : ι) := axis_bounds hp hf.pd.inv.posSemidef (A i).hermQ (A i).idemQ
    (hX i) (hU i) (hQX i) (hQU i) (heq i) (hbound i) (hf.cube i) (hf.pos i) (hslack i)
  obtain ⟨h, u, hj, hd, hc⟩ := good_direction X U M⁻¹ L p r (trialJac X U p C M x r)
    hX hU hf.pd.inv.posSemidef hpos hf.pos (fun i => hpos _ (axes i).1)
    (fun i => linear_smul_ineq hpos (axes i).2.1)
    (fun i => linear_smul_ineq hpos (axes i).2.2)
  refine ⟨h, u, ?_, hd, hc⟩
  intro i
  exact (sub_eq_zero.mp (congrFun hj i)).symm

end
end MatrixDiscrepancy
