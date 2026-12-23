import Applications.Discrepancy.Signing.Theory.Base

/-!
# The capped spectral estimate
One functional calculus for each summand turns the scalar cap into a Hermitian
upper estimate. No continuity of eigenvectors in the summand is needed.
-/

namespace MatrixDiscrepancy
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {δ : Type} [Fintype δ] [DecidableEq δ]

/-- A fixed support projection and a continuous family of Hermitian upper estimates.
The slopes give a global affine majorant touching the estimate at the base point. -/
structure SpectralCap (B : Matrix δ δ ℂ) (p : ℕ) where
  Q : Matrix δ δ ℂ
  H : ℝ → ℝ → Matrix δ δ ℂ
  hermQ : Q.IsHermitian
  idemQ : Q * Q = Q
  rankQ : Q.rank ≤ B.rank
  hermH : ∀ x r, (H x r).IsHermitian
  contH : Continuous (fun v : ℝ × ℝ => H v.1 v.2)
  lower : ∀ x r : ℝ, |x| ≤ 1 → 0 < r → x • B ≤ H x r
  reserve : Matrix δ δ ℂ
  upper : ∀ x r : ℝ, H x r ≤ x • B + ((p : ℝ) * r) • reserve
  slopes : ∀ x r : ℝ, |x| ≤ 1 → 0 < r →
    ∃ X U : Matrix δ δ ℂ, X.IsHermitian ∧ U.IsHermitian ∧
      Q * X = X ∧ Q * U = U ∧ (p : ℝ) • X ^ 2 ≤ U ∧
      U ≤ (4 / ((p : ℝ) * r ^ 2)) • (1 : Matrix δ δ ℂ) ∧
      ∀ y s : ℝ, H y s ≤ H x r + ((y-x) • X + (s-r) • U)

namespace Clip
noncomputable section

/-- In a fixed orthonormal basis, assign a real eigenvalue to each coordinate. -/
def inBasis (V : unitary (Matrix δ δ ℂ)) : (δ → ℝ) →ₗ[ℝ] Matrix δ δ ℂ where
  toFun f := V.val * diagonal (fun i => (f i : ℂ)) * star V.val
  map_add' f g := by
    simp only [Pi.add_apply, Complex.ofReal_add, ← diagonal_add, mul_add, add_mul]
  map_smul' c f := by
    change V.val * diagonal (fun i => ((c • f i : ℝ) : ℂ)) * star V.val =
      c • (V.val * diagonal (fun i => (f i : ℂ)) * star V.val)
    have e : (fun i => ((c • f i : ℝ) : ℂ)) = c • (fun i => (f i : ℂ)) := by
      ext1 i
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    rw [e, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

variable (V : unitary (Matrix δ δ ℂ))

lemma inBasis_herm (f : δ → ℝ) : (inBasis V f).IsHermitian := by
  apply isHermitian_mul_mul_conjTranspose V.val
  apply isHermitian_diagonal_iff.mpr
  intro i
  exact Complex.conj_ofReal _

lemma inBasis_mul (f g : δ → ℝ) :
    inBasis V (f * g) = inBasis V f * inBasis V g := by
  change V.val * diagonal (fun i => ((f i * g i : ℝ) : ℂ)) * star V.val =
    (V.val * diagonal (fun i => (f i : ℂ)) * star V.val) *
    (V.val * diagonal (fun i => (g i : ℂ)) * star V.val)
  simp only [mul_assoc]
  rw [← mul_assoc (star V.val) V.val, Unitary.coe_star_mul_self, one_mul,
      ← mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

lemma inBasis_one : inBasis V 1 = 1 := by
  change V.val * diagonal (fun _ => ((1 : ℝ) : ℂ)) * star V.val = _
  simp only [Complex.ofReal_one, diagonal_one, mul_one]
  exact Unitary.coe_mul_star_self V

lemma inBasis_mono {f g : δ → ℝ} (h : ∀ i, f i ≤ g i) :
    inBasis V f ≤ inBasis V g := by
  rw [← sub_nonneg, ← map_sub, Matrix.nonneg_iff_posSemidef]
  apply PosSemidef.mul_mul_conjTranspose_same _ V.val
  apply PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h i))

/-- A scalar cap and a fixed branch at a tie. -/
def cap (p x r a : ℝ) := min (x * a + p * r * a ^ 2) |a|

def slope (p x r a : ℝ) := if x * a + p * r * a ^ 2 ≤ |a| then a else 0

lemma lin_abs {x : ℝ} (hx : |x| ≤ 1) (a : ℝ) : |x * a| ≤ |a| := by
  simpa [abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg a)

lemma cap_lower {p x r : ℝ} (hp : 0 < p) (hx : |x| ≤ 1) (hr : 0 < r) (a : ℝ) :
    x * a ≤ cap p x r a := by
  apply le_min
  · exact le_add_of_nonneg_right (mul_nonneg (mul_pos hp hr).le (sq_nonneg _))
  · exact (le_abs_self _).trans (lin_abs hx a)

/-- On the uncapped branch p r |a| ≤ 2. Squaring gives the scale slope bound. -/
lemma slope_bound {p x r : ℝ} (hp : 0 < p) (hx : |x| ≤ 1) (hr : 0 < r) (a : ℝ) :
    p * slope p x r a ^ 2 ≤ 4 / (p * r ^ 2) := by
  have hpr := mul_pos hp (sq_pos_of_pos hr)
  unfold slope
  split
  next h =>
    by_cases ha : a = 0
    · rw [ha, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact div_nonneg (by norm_num) hpr.le
    have h₁ : p * r * |a| ≤ 2 := by
      apply le_of_mul_le_mul_right _ (abs_pos.mpr ha)
      rw [mul_assoc (p * r), ← sq, sq_abs]
      linarith only [h, (abs_le.mp (lin_abs hx a)).1]
    have h₂ := pow_le_pow_left₀ (mul_nonneg (mul_pos hp hr).le (abs_nonneg a)) h₁ 2
    rw [mul_pow, sq_abs] at h₂
    apply (le_div_iff₀ hpr).mpr
    linarith only [h₂]
  next =>
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact div_nonneg (by norm_num) hpr.le

lemma cap_majorant (p x r y s a : ℝ) :
    cap p y s a ≤ cap p x r a +
      ((y-x) * slope p x r a + (s-r) * (p * slope p x r a ^ 2)) := by
  unfold cap slope
  split
  next h =>
    rw [min_eq_left h]
    apply (min_le_left _ _).trans
    exact le_of_eq (by ring)
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      min_le_right (y * a + p * s * a ^ 2) |a|

/-- The support multiplier is a ⋅ a⁻¹, also at zero. -/
def support (f : δ → ℝ) : δ → ℝ := f * f⁻¹

omit [Fintype δ] [DecidableEq δ] in
lemma support_zero {f : δ → ℝ} {i : δ} (h : f i = 0) : support f i = 0 := by
  simp [support, h]

omit [Fintype δ] [DecidableEq δ] in
lemma support_one {f : δ → ℝ} {i : δ} (h : f i ≠ 0) : support f i = 1 := by
  simp [support, h]

omit [Fintype δ] [DecidableEq δ] in
lemma support_idem (f : δ → ℝ) : support f * support f = support f := by
  ext1 i
  by_cases hi : f i = 0
  · simp [support_zero hi]
  · simp [support_one hi]

/-- The projection factors through B, so its rank is at most the rank of B. -/
lemma support_rank (f : δ → ℝ) :
    (inBasis V (support f)).rank ≤ (inBasis V f).rank := by
  rw [support, inBasis_mul]
  exact rank_mul_le_left _ _

/-- Real spectral data give all required inequalities in the matrix order. -/
def make (f : δ → ℝ) (p : ℕ) (hp : 2 ≤ p) : SpectralCap (inBasis V f) p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  refine
    { Q := inBasis V (support f)
      H := fun x r => inBasis V (fun i => cap p x r (f i))
      hermQ := inBasis_herm _ _
      idemQ := ?_
      rankQ := support_rank _ _
      hermH := fun _ _ => inBasis_herm _ _
      contH := ?_
      lower := ?_
      reserve := (inBasis V f) ^ 2
      upper := ?_
      slopes := ?_ }
  · rw [← inBasis_mul, support_idem]
  · apply (inBasis V).continuous_of_finiteDimensional.comp
      (f := fun v : ℝ × ℝ => (fun i => cap p v.1 v.2 (f i)))
    apply continuous_pi
    intro i
    unfold cap
    fun_prop
  · intro x r hx hr
    rw [← map_smul]
    exact inBasis_mono V (fun i => cap_lower hp' hx hr (f i))
  · intro x r
    rw [sq, ← inBasis_mul, ← map_smul, ← map_smul, ← map_add]
    apply inBasis_mono
    intro i
    simp only [cap, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, sq]
    exact min_le_left _ _
  · intro x r hx hr
    let g := fun i => slope p x r (f i)
    let u : δ → ℝ := (p : ℝ) • (g * g)
    refine ⟨inBasis V g, inBasis V u, inBasis_herm _ _, inBasis_herm _ _,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [← inBasis_mul]
      apply congrArg
      ext1 i
      by_cases hi : f i = 0
      · simp [support_zero hi, g, slope, hi]
      · simp [support_one hi]
    · rw [← inBasis_mul]
      apply congrArg
      ext1 i
      by_cases hi : f i = 0
      · simp [support_zero hi, u, g, slope, hi]
      · simp [support_one hi]
    · rw [sq, ← inBasis_mul, ← map_smul]
    · rw [← inBasis_one V, ← map_smul]
      apply inBasis_mono
      intro i
      simpa only [u, g, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul, mul_one, sq]
        using slope_bound hp' hx hr (f i)
    · intro y s
      rw [← map_smul, ← map_smul, ← map_add, ← map_add]
      apply inBasis_mono
      intro i
      simpa only [u, g, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul, sq]
        using cap_majorant p x r y s (f i)

end
end Clip

/-- For a Hermitian input, construct the capped upper matrix and its two slopes. -/
noncomputable def spectralCap (B : Matrix δ δ ℂ) (hB : B.IsHermitian)
    (p : ℕ) (hp : 2 ≤ p) : SpectralCap B p := by
  have h : B = Clip.inBasis hB.eigenvectorUnitary hB.eigenvalues := hB.spectral_theorem
  exact h.symm ▸ Clip.make hB.eigenvectorUnitary hB.eigenvalues p hp

theorem spectralCap_reserve (B : Matrix δ δ ℂ) (hB : B.IsHermitian)
    (p : ℕ) (hp : 2 ≤ p) : (spectralCap B hB p hp).reserve = B ^ 2 := by
  have transport (C D : Matrix δ δ ℂ) (hc : C = D) (a : SpectralCap C p) :
      (hc ▸ a : SpectralCap D p).reserve = a.reserve := by subst D; rfl
  unfold spectralCap
  rw [transport]
  change (Clip.inBasis hB.eigenvectorUnitary hB.eigenvalues) ^ 2 = B ^ 2
  exact congrArg (fun A => A ^ 2) hB.spectral_theorem.symm

end MatrixDiscrepancy
