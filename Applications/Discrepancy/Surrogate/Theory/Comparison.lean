import Applications.Discrepancy.Signing.Theory.Existence
import Applications.Discrepancy.Surrogate.Theory.Support
import Applications.Discrepancy.Surrogate.Theory.Grid

/-!
# The same proof with the finite grid of the rational algorithm

The estimate on each spectral coordinate equals a combination of matrix
polynomials. The reserve cost includes both the grid error and a possible
one percent loss in the normalization. The final cap and descent theorems
are shared with the spectral proof.
-/
namespace MatrixDiscrepancy.Binomial
open Matrix Clip WeightedCap
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]

theorem eval_grid (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) (x r : ℝ) :
    (makeGrid V f hf m p hm hp).H x r =
      ∑ k ∈ Finset.range (m+1), cap p x r (grid m k) •
        piece (inBasis V f) (inBasis V (support f)) m k := by
  rw [weighted_pieces_eq]
  change inBasis V (fun i => cost _ (wt f m i) (grid m) p x r) = _
  apply congrArg
  ext1 i
  rw [cost_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

def qgrid (m k : ℕ) : ℚ := 2 * (k : ℚ) / m - 1
def qcap (m p : ℕ) (x r : ℚ) (k : ℕ) :=
  min (x * qgrid m k + p * r * (qgrid m k)^2) |qgrid m k|

theorem cast_cap (m p : ℕ) (x r : ℚ) (k : ℕ) :
    (qcap m p x r k : ℝ) = cap p x r (grid m k) := by
  unfold qcap qgrid cap grid
  push_cast
  rfl

theorem grid_rational (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) (x r : ℚ)
    (hB : inBasis V f ∈ gaussianRat.matrix) :
    (makeGrid V f hf m p hm hp).H x r ∈ gaussianRat.matrix := by
  rw [eval_grid]
  simpa only [cast_cap] using weighted_pieces_rational hB (support_rational V f hB) m (qcap m p x r)
/-- The cap selected by the grid construction really does have Gaussian
rational entries on Gaussian rational data. No spectral data are input. -/
theorem bcap_rational (B : Matrix δ δ ℂ) (hB : B.IsHermitian) (hc : ‖B‖ ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) (x r : ℚ) (hRat : B ∈ gaussianRat.matrix) :
    (bcap B hB hc m p hm hp).H x r ∈ gaussianRat.matrix := by
  have transport (C D : Matrix δ δ ℂ) (h : C = D) (a : SpectralCap C p) :
      (h ▸ a : SpectralCap D p).H = a.H := by subst D; rfl
  unfold bcap
  rw [transport]
  apply grid_rational
  have h : inBasis hB.eigenvectorUnitary hB.eigenvalues = B := hB.spectral_theorem.symm
  exact h.symm ▸ hRat


/-- The two losses together fit inside the original 16 units of margin. -/
theorem budget {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hsize : 32 * Fintype.card ι * p ≤ m)
    (B : ι → Matrix δ δ ℂ) (hB : ∀ i, (B i).IsHermitian) (hc : ∀ i, ‖B i‖ ≤ 1)
    (hv : (p : ℝ) • (∑ i, (B i)^2) ≤ ((100/99:ℝ)^2) • (1 : Matrix δ δ ℂ)) :
    (p : ℝ) • (∑ i, (bcap (B i) (hB i) (hc i) m p hm hp).reserve) ≤
      (17/16:ℝ) • (1 : Matrix δ δ ℂ) := by
  have ho := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => bcap_reserve (B i) (hB i) (hc i) m p hm hp)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ] at ho
  refine (smul_le_smul_of_nonneg_left ho (Nat.cast_nonneg p (α := ℝ))).trans ?_
  rw [smul_add, smul_smul, smul_smul]
  refine (add_le_add hv le_rfl).trans ?_
  rw [← add_smul]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  have hs : (32 : ℝ) * Fintype.card ι * p ≤ m := by exact_mod_cast hsize
  have hcost : (p:ℝ) * Fintype.card ι * (m:ℝ)⁻¹ ≤ 1/32 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0:ℝ) < m)]
    linarith
  linarith

theorem grid_signing [DecidableEq ι] {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hsize : 32 * Fintype.card ι * p ≤ m)
    (B : ι → Matrix δ δ ℂ) (hB : ∀ i, (B i).IsHermitian) (hc : ∀ i, ‖B i‖ ≤ 1)
    (hr : ∀ i, (B i).rank ≤ 2^p)
    (hv : (p : ℝ) • (∑ i, (B i)^2) ≤ ((100/99:ℝ)^2) • (1 : Matrix δ δ ℂ))
    (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
          (∑ i, (s i - z i) • B i) ≤ (32 : ℝ) • (1 : Matrix δ δ ℂ) := by
  let A := fun i => bcap (B i) (hB i) (hc i) m p hm hp
  have hinit := initial_feasible A hp hr (budget hp hm hsize B hB hc hv) z hz
  obtain ⟨s, hs, he⟩ := rounding endpoint hp hinit
  refine ⟨s, hs, ?_⟩
  simp only [sub_smul, Finset.sum_sub_distrib]
  exact sub_le_iff_le_add.mpr he

end
end MatrixDiscrepancy.Binomial
