import Applications.Discrepancy.Signing.Theory.State
import Applications.Discrepancy.Signing.Theory.Normalization
import Applications.Discrepancy.Signing.Theory.Faces
import Applications.Discrepancy.Signing.Theory.Compression
import Applications.Discrepancy.Curvature.Theory.Select

/-!
The rank budget, the variance budget and the initial state.
At x = z the linear contribution cancels. A free margin of 16I suffices.
-/
namespace MatrixDiscrepancy

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι δ : Type} [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ]
variable {p : ℕ} {B : ι → Matrix δ δ ℂ}

private theorem gap_init {D : Matrix δ δ ℂ} (a : SpectralCap D p) (hp : 2 ≤ p)
    (hrank : D.rank ≤ 2 ^ p) {x : ℝ} (hx : |x| ≤ 1) :
    0 < gap a x 15 ((16 : ℝ) • (1 : Matrix δ δ ℂ)) := by
  have hinv : ((16 : ℝ) • (1 : Matrix δ δ ℂ))⁻¹ = (1/16 : ℝ) • (1 : Matrix δ δ ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, one_mul, smul_smul]
    norm_num
  have hm : moment p (compMat a) ((16 : ℝ) • 1) ≤ 1 := by
    rw [cap_moment, hinv]
    exact initial_moment hp a.hermQ a.idemQ (a.rankQ.trans hrank)
  have hx2 : x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [gap, sub_pos]
  apply lt_of_le_of_lt (b := 50) (by linarith only [hm])
  rw [lt_div_iff₀ (by linarith only [hx2] : 0 < 4 - x^2)]
  nlinarith [sq_nonneg x]

omit [DecidableEq ι] in
private theorem margin_init (A : ∀ i, SpectralCap (B i) p)
    (hv : (p : ℝ) • (∑ i, (A i).reserve) ≤ (17/16 : ℝ) • 1) (z : ι → ℝ) :
    (16 : ℝ) • (1 : Matrix δ δ ℂ) + (∑ i, (A i).H (z i) 15) ≤
      (32 : ℝ) • (1 : Matrix δ δ ℂ) + ∑ i, z i • B i := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (A i).upper (z i) 15)
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, mul_comm (p : ℝ), ← smul_smul] at hsum
  refine (add_le_add le_rfl hsum).trans ?_
  rw [add_comm (∑ i, z i • B i), ← add_assoc]
  apply add_le_add_left
  have hle : (15 : ℝ) • ((p : ℝ) • (∑ i, (A i).reserve)) ≤ (15 : ℝ) • (17/16 : ℝ) • (1 : Matrix δ δ ℂ) :=
    smul_le_smul_of_nonneg_left hv (by norm_num)
  refine (add_le_add le_rfl hle).trans ?_
  rw [smul_smul, ← add_smul, Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (by norm_num)

omit [DecidableEq ι] in
/-- The initial choice works for every z in the closed cube, including endpoints. -/
theorem initial_feasible (A : ∀ i, SpectralCap (B i) p) (hp : 2 ≤ p)
    (hrank : ∀ i, (B i).rank ≤ 2 ^ p) (hv : (p : ℝ) • (∑ i, (A i).reserve) ≤ (17/16 : ℝ) • 1)
    (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    Feas A ((32 : ℝ) • 1 + ∑ i, z i • B i) z (fun _ => 15) ((16 : ℝ) • 1) :=
  ⟨hz, fun _ => by norm_num, Matrix.PosDef.one.smul (by norm_num), margin_init A hv z,
    fun i => gap_init (A i) hp (hrank i) (hz i)⟩

/-- The endpoint theorem suffices to solve the full one-sided problem. -/
theorem normalized_of_endpoint (he : Endpoint) : NormalizedBound := by
  intro ι δ _ _ _ _ p hp B hB hrank hv z hz
  let A := fun i => spectralCap (B i) (hB i) p hp
  have hv' : (p : ℝ) • (∑ i, (A i).reserve) ≤ (17/16 : ℝ) • (1 : Matrix δ δ ℂ) := by
    simp only [A, spectralCap_reserve]
    refine hv.trans ?_
    simpa using smul_le_smul_of_nonneg_right (show (1:ℝ) ≤ 17/16 by norm_num)
      (show (0 : Matrix δ δ ℂ) ≤ 1 from zero_le_one)
  obtain ⟨s, hs, h⟩ := rounding he hp (initial_feasible A hp hrank hv' z hz)
  refine ⟨s, hs, ?_⟩
  simp only [sub_smul, Finset.sum_sub_distrib]
  exact sub_le_iff_le_add.mpr h

end MatrixDiscrepancy
