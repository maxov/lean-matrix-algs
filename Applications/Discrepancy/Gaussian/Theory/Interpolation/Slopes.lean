import Applications.Discrepancy.Surrogate.Theory.Grid
import Applications.Discrepancy.Surrogate.Theory.Support

/-!
# Rational supporting planes for the binomial cap

The first and second moments below are finite sums of matrix polynomials.
Their coefficients select a branch separately at each rational grid point.
At a tie, the linear branch is retained. The resulting plane bounds the
cap globally, so trial points do not have to keep that choice of branch.
-/
namespace MatrixDiscrepancy.Binomial
open Matrix Clip WeightedCap
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {δ : Type} [Fintype δ] [DecidableEq δ]

def gridX (B Q : Matrix δ δ ℂ) (m p : ℕ) (x r : ℝ) :=
  ∑ k ∈ Finset.range (m+1), slope p x r (grid m k) • piece B Q m k

def gridU (B Q : Matrix δ δ ℂ) (m p : ℕ) (x r : ℝ) :=
  ∑ k ∈ Finset.range (m+1), ((p : ℝ) * slope p x r (grid m k)^2) • piece B Q m k

theorem gridX_eq (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (m p : ℕ) (x r : ℝ) :
    gridX (inBasis V f) (inBasis V (support f)) m p x r =
      inBasis V (fun i => slopeX (Finset.range (m+1)) (wt f m i) (grid m) p x r) := by
  rw [gridX, weighted_pieces_eq]
  apply congrArg
  ext1 i
  rw [slopeX, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem gridU_eq (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (m p : ℕ) (x r : ℝ) :
    gridU (inBasis V f) (inBasis V (support f)) m p x r =
      inBasis V (fun i => slopeU (Finset.range (m+1)) (wt f m i) (grid m) p x r) := by
  rw [gridU, weighted_pieces_eq]
  apply congrArg
  ext1 i
  rw [slopeU, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold wt
  ring

/-- All analytic requirements for this particular pair of finite sums. -/
def GridPlane {B : Matrix δ δ ℂ} {p : ℕ} (A : SpectralCap B p) (m : ℕ) (x r : ℝ) : Prop :=
  let X := gridX B A.Q m p x r
  let U := gridU B A.Q m p x r
  X.IsHermitian ∧ U.IsHermitian ∧ A.Q * X = X ∧ A.Q * U = U ∧
    (p:ℝ) • X ^ 2 ≤ U ∧ U ≤ (4 / ((p:ℝ) * r ^ 2)) • (1 : Matrix δ δ ℂ) ∧
    ∀ y s : ℝ, A.H y s ≤ A.H x r + ((y-x) • X + (s-r) • U)

theorem makeGrid_plane (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) (x r : ℝ) (hx : |x| ≤ 1) (hr : 0 < r) :
    GridPlane (makeGrid V f hf m p hm hp) m x r := by
  let s := Finset.range (m+1)
  let X := fun i => slopeX s (wt f m i) (grid m) p x r
  let U := fun i => slopeU s (wt f m i) (grid m) p x r
  have h (i : δ) := wt_bounds f m hm i (hf i)
  have hp0 : 0 < p := by omega
  have hs (i : δ) := slope_bounds (v := grid m) (h i).1 (h i).2.1 hp0 hx hr
  have hz (i : δ) (hi : f i = 0) : X i = 0 ∧ U i = 0 :=
    (zero_weights (p := p) (v := grid m) (x := x) (r := r)
      (s := s) (w := wt f m i) fun k _ => by simp [wt, support_zero hi]).2
  have hQ : (makeGrid V f hf m p hm hp).Q = inBasis V (support f) := rfl
  have hH (y z : ℝ) : (makeGrid V f hf m p hm hp).H y z =
      inBasis V (fun i => cost s (wt f m i) (grid m) p y z) := rfl
  simp only [GridPlane, hQ, hH, gridX_eq, gridU_eq]
  refine ⟨inBasis_herm _ _, inBasis_herm _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← inBasis_mul]
    apply congrArg
    change support f * X = X
    ext1 i
    by_cases hi : f i = 0
    · simp [(hz i hi).1]
    · simp [support_one hi]
  · rw [← inBasis_mul]
    apply congrArg
    change support f * U = U
    ext1 i
    by_cases hi : f i = 0
    · simp [(hz i hi).2]
    · simp [support_one hi]
  · rw [sq, ← inBasis_mul, ← map_smul]
    exact inBasis_mono V fun i => by simpa only [sq] using! (hs i).2.1
  · rw [← inBasis_one V, ← map_smul]
    refine inBasis_mono V fun i => ?_
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (hs i).2.2
  · intro y z
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    exact inBasis_mono V fun i => WeightedCap.majorant (h i).1 y z

theorem bcap_plane (B : Matrix δ δ ℂ) (hB : B.IsHermitian) (hc : ‖B‖ ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) (x r : ℝ) (hx : |x| ≤ 1) (hr : 0 < r) :
    GridPlane (bcap B hB hc m p hm hp) m x r := by
  have transport (C D : Matrix δ δ ℂ) (h : C = D) (a : SpectralCap C p) :
      GridPlane a m x r → GridPlane (h ▸ a : SpectralCap D p) m x r := by
    subst D
    exact id
  unfold bcap
  apply transport
  exact makeGrid_plane _ _ _ _ _ _ _ _ _ hx hr

theorem bcap_Q_rational (B : Matrix δ δ ℂ) (hB : B.IsHermitian) (hc : ‖B‖ ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) (hRat : B ∈ gaussianRat.matrix) :
    (bcap B hB hc m p hm hp).Q ∈ gaussianRat.matrix := by
  have transport (C D : Matrix δ δ ℂ) (h : C = D) (a : SpectralCap C p) :
      (h ▸ a : SpectralCap D p).Q = a.Q := by subst D; rfl
  unfold bcap
  rw [transport]
  have he : inBasis hB.eigenvectorUnitary hB.eigenvalues = B := hB.spectral_theorem.symm
  exact support_rational hB.eigenvectorUnitary hB.eigenvalues (he.symm ▸ hRat)

/-- Gaussian rational slopes with the full global majorant and support
conditions. Both witnesses are the explicit finite sums above. -/
theorem bcap_slopes (B : Matrix δ δ ℂ) (hB : B.IsHermitian) (hc : ‖B‖ ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) (x r : ℚ) (hRat : B ∈ gaussianRat.matrix)
    (hx : |(x:ℝ)| ≤ 1) (hr : 0 < (r:ℝ)) :
    let A := bcap B hB hc m p hm hp
    ∃ X U : Matrix δ δ ℂ, X ∈ gaussianRat.matrix ∧ U ∈ gaussianRat.matrix ∧
      X.IsHermitian ∧ U.IsHermitian ∧ A.Q * X = X ∧ A.Q * U = U ∧
      (p:ℝ) • X ^ 2 ≤ U ∧ U ≤ (4 / ((p:ℝ) * (r:ℝ) ^ 2)) • (1 : Matrix δ δ ℂ) ∧
      ∀ y s : ℝ, A.H y s ≤ A.H x r + ((y-(x:ℝ)) • X + (s-(r:ℝ)) • U) := by
  intro A
  have hq := bcap_Q_rational B hB hc m p hm hp hRat
  obtain ⟨_,hX,hU⟩ := cap_and_slopes_rational hRat hq m p x r
  exact ⟨gridX B A.Q m p x r, gridU B A.Q m p x r, hX, hU,
    bcap_plane B hB hc m p hm hp x r hx hr⟩

end
end MatrixDiscrepancy.Binomial
