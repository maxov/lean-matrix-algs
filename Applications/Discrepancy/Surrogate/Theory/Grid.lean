import Applications.Discrepancy.Surrogate.Theory.WeightedCap
import Applications.Discrepancy.Surrogate.Theory.Binomial

/-!
# The binomial surrogate as a full spectral cap

The same descent and compactness proof works for a finite mixture of grid
values on each eigenspace. The weaker slope inequality p X² ≤ U is enough.
-/
namespace MatrixDiscrepancy.Binomial
open Matrix Clip WeightedCap
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {δ : Type} [Fintype δ] [DecidableEq δ]

def wt (f : δ → ℝ) (m : ℕ) (i : δ) (k : ℕ) := support f i * mass m k (f i)
def second (f : δ → ℝ) (m : ℕ) (i : δ) :=
  ∑ k ∈ Finset.range (m+1), wt f m i k * grid m k ^ 2

omit [Fintype δ] [DecidableEq δ] in
lemma wt_bounds (f : δ → ℝ) (m : ℕ) (hm : 0 < m) (i : δ) (hi : |f i| ≤ 1) :
    (∀ k ∈ Finset.range (m+1), 0 ≤ wt f m i k) ∧
    (∑ k ∈ Finset.range (m+1), wt f m i k) ≤ 1 ∧
    (∑ k ∈ Finset.range (m+1), wt f m i k * grid m k) = f i ∧
    second f m i ≤ (f i)^2 + (m:ℝ)⁻¹ := by
  rcases eq_or_ne (f i) 0 with h0|hn
  · simp [second, wt, support_zero h0, h0]
  · obtain ⟨a,b,c⟩ := moments m (f i) hm
    simp only [second, wt, support_one hn, one_mul]
    refine ⟨fun k _ => mass_nonneg m k (f i) hi, a.le, b, ?_⟩
    rw [c, div_eq_mul_inv]
    exact add_le_add_right (mul_le_of_le_one_left (by positivity) (by nlinarith)) _

def makeGrid (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) : SpectralCap (inBasis V f) p := by
  let s := Finset.range (m+1)
  let c := fun x r i => cost s (wt f m i) (grid m) p x r
  have h (i : δ) := wt_bounds f m hm i (hf i)
  have hp0 : 0 < p := by omega
  refine { Q := inBasis V (support f)
           H := fun x r => inBasis V (c x r)
           hermQ := inBasis_herm _ _
           idemQ := ?_
           rankQ := support_rank _ _
           hermH := fun _ _ => inBasis_herm _ _
           contH := ?_
           lower := ?_
           reserve := inBasis V (second f m)
           upper := ?_
           slopes := ?_ }
  · rw [← inBasis_mul, support_idem]
  · apply (inBasis V).continuous_of_finiteDimensional.comp (f := fun z : ℝ × ℝ => c z.1 z.2)
    exact continuous_pi fun i => continuous_cost _ _ _ _
  · intro x r hx hr
    rw [← map_smul]
    apply inBasis_mono
    intro i
    have hh := WeightedCap.lower (v := grid m) (h i).1 hp0 hx hr
    rw [(h i).2.2.1] at hh
    exact hh
  · intro x r
    rw [← map_smul, ← map_smul, ← map_add]
    apply inBasis_mono
    intro i
    have hh := WeightedCap.upper (p := p) (x := x) (r := r) (v := grid m) (h i).1
    rw [(h i).2.2.1] at hh
    exact hh
  · intro x r hx hr
    let X := fun i => slopeX s (wt f m i) (grid m) p x r
    let U := fun i => slopeU s (wt f m i) (grid m) p x r
    have hs (i : δ) := slope_bounds (v := grid m) (h i).1 (h i).2.1 hp0 hx hr
    have hz (i : δ) (hi : f i = 0) : X i = 0 ∧ U i = 0 :=
      (zero_weights (p := p) (v := grid m) (x := x) (r := r)
        (s := s) (w := wt f m i) fun k _ => by simp [wt, support_zero hi]).2
    refine ⟨inBasis V X, inBasis V U, inBasis_herm _ _, inBasis_herm _ _,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [← inBasis_mul]
      apply congrArg
      ext1 i
      by_cases hi : f i = 0
      · simp [(hz i hi).1]
      · simp [support_one hi]
    · rw [← inBasis_mul]
      apply congrArg
      ext1 i
      by_cases hi : f i = 0
      · simp [(hz i hi).2]
      · simp [support_one hi]
    · rw [sq, ← inBasis_mul, ← map_smul]
      exact inBasis_mono V fun i => by
        simpa only [sq] using! (hs i).2.1
    · rw [← inBasis_one V, ← map_smul]
      refine inBasis_mono V fun i => ?_
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact (hs i).2.2
    · intro y z
      rw [← map_smul, ← map_smul, ← map_add, ← map_add]
      exact inBasis_mono V fun i => WeightedCap.majorant (h i).1 y z

/-- The extra variance per summand costs at most 1/m in every direction. -/
theorem grid_reserve (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) :
    (makeGrid V f hf m p hm hp).reserve ≤
       (inBasis V f) ^ 2 + (m:ℝ)⁻¹ • (1 : Matrix δ δ ℂ) := by
  change inBasis V (second f m) ≤ _
  rw [sq, ← inBasis_mul, ← inBasis_one V, ← map_smul, ← map_add]
  apply inBasis_mono
  intro i
  simpa only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sq]
    using (wt_bounds f m hm i (hf i)).2.2.2

theorem abs_eval {B : Matrix δ δ ℂ} (hB : B.IsHermitian) (hc : ‖B‖ ≤ 1)
    (i : δ) : |hB.eigenvalues i| ≤ 1 := by
  have := Nonempty.intro i
  rw [← Real.norm_eq_abs]
  exact (spectrum.norm_le_norm_of_mem (hB.eigenvalues_mem_spectrum_real i)).trans hc

/-- A binomial cap for every Hermitian contraction. -/
def bcap (B : Matrix δ δ ℂ) (hB : B.IsHermitian) (hc : ‖B‖ ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) : SpectralCap B p := by
  have h : B = inBasis hB.eigenvectorUnitary hB.eigenvalues := hB.spectral_theorem
  exact h.symm ▸ makeGrid hB.eigenvectorUnitary hB.eigenvalues (abs_eval hB hc) m p hm hp

theorem bcap_reserve (B : Matrix δ δ ℂ) (hB : B.IsHermitian) (hc : ‖B‖ ≤ 1)
    (m p : ℕ) (hm : 0 < m) (hp : 2 ≤ p) :
    (bcap B hB hc m p hm hp).reserve ≤ B^2 + (m:ℝ)⁻¹ • (1 : Matrix δ δ ℂ) := by
  have transport (C D : Matrix δ δ ℂ) (h : C = D) (a : SpectralCap C p) :
      (h ▸ a : SpectralCap D p).reserve = a.reserve := by subst D; rfl
  unfold bcap
  rw [transport]
  have hh := grid_reserve hB.eigenvectorUnitary _ (abs_eval hB hc) m p hm hp
  have eq : inBasis hB.eigenvectorUnitary hB.eigenvalues = B := hB.spectral_theorem.symm
  exact hh.trans_eq (by rw [eq])

end
end MatrixDiscrepancy.Binomial
