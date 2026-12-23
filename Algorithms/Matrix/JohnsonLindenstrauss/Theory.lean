import Foundations.Probability.SignMoments
import Foundations.Probability.Risk

/-!
# Johnson–Lindenstrauss with random signs

We use the dense binary construction from Achlioptas,
[Database-friendly random projections](https://doi.org/10.1016/S0022-0000(03)00025-4).
Each entry consumes one independent uniform bit. A single matrix serves
every query. The union bound requires only that the list of vectors to
protect be fixed before drawing it.

The upper tail uses a Gaussian moment bound obtained by pairing signs.
The lower tail uses the second and fourth moments. Neither proof needs
a continuous random source.
-/

namespace MatrixAlgorithms.JL
noncomputable section
open SC Finset

variable {I Q : Type} [Fintype I] [Fintype Q] {k : ℕ} {ε δ : ℝ}

/-- Squared length in the sketch. Dividing once at the end avoids evaluating
a square root when the caller needs only length estimates. -/
def estimate (ω : Fin k → I → Bool) (v : I → ℝ) : ℝ :=
  (∑ j, (proj v (ω j))^2) / k

/-- The linear map divides each signed sum by the square root of the row count. -/
def embed (ω : Fin k → I → Bool) : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun v j := proj v (ω j) / Real.sqrt k
  map_add' v w := by
    ext j
    simp [proj, mul_add, sum_add_distrib, add_div]
  map_smul' a v := by
    ext j
    simp only [proj, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc,
      mul_sum, mul_left_comm a]

theorem energy_embed (ω : Fin k → I → Bool) (v : I → ℝ) :
    energy (embed ω v) = estimate ω v := by
  simp [energy, embed, div_pow, Real.sq_sqrt, estimate, sum_div]

theorem estimate_zero (ω : Fin k → I → Bool) : estimate ω 0 = 0 := by
  simp [estimate, proj]

variable [DecidableEq I]

private theorem upper (v : I → ℝ) (hv : 0 < energy v)
    (hε : 0 < ε) (he : ε ≤ 1) (hk : 0 < k) :
    risk (fun ω : Fin k → I → Bool => estimate ω v ≤ (1+ε) * energy v) ≤
      Real.exp (-(k : ℝ) * (ε^2 / 8)) := by
  let b := 2 * energy v / ε
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < b + 2 * energy v := by positivity
  apply risk_average_le (fun w => (proj v w)^2) (inv_pos.mpr hd) _ hk
  simp only [inv_mul_eq_div]
  refine (proj_exp_sq v hb).trans ?_
  rw [show (b + 2 * energy v) / b = 1 + ε by unfold b; field_simp,
    show (1+ε) * energy v / (b + 2 * energy v) = ε / 2 by
      rw [div_eq_iff hd.ne']; unfold b; field_simp]
  apply Real.sqrt_le_iff.mpr
  refine ⟨Real.exp_nonneg _, ?_⟩
  rw [sq, ← Real.exp_add]
  apply le_trans _ (Real.quadratic_le_exp_of_nonneg (by nlinarith))
  linarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr he), show 0 ≤ ε^4 by positivity]

private theorem lower (v : I → ℝ) (hv : 0 < energy v)
    (hε : 0 < ε) (hk : 0 < k) :
    risk (fun ω : Fin k → I → Bool => (1-ε) * energy v ≤ estimate ω v) ≤
      Real.exp (-(k : ℝ) * (ε^2 / 8)) := by
  let t := ε / (3 * energy v)
  have ht : 0 < t := by unfold t; positivity
  have htE : t * energy v = ε / 3 := by unfold t; field_simp
  have moment : av (fun w => Real.exp (t * -(proj v w)^2)) ≤
      Real.exp (t * (-((1-ε) * energy v)) - ε^2 / 8) := by
    simp only [mul_neg]
    refine (proj_exp_neg_sq v ht.le).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_left_comm t, htE]
    nlinarith
  simpa only [sum_neg_distrib, neg_div, neg_le_neg_iff, estimate] using
    risk_average_le (fun w => -(proj v w)^2) ht moment hk

/-- Two-sided relative error for a fixed vector, including the zero vector. -/
theorem single (v : I → ℝ) (hε : 0 < ε) (he : ε ≤ 1) (hk : 0 < k) :
    risk (fun ω : Fin k → I → Bool => |estimate ω v - energy v| ≤ ε * energy v) ≤
      2 * Real.exp (-(k : ℝ) * ε^2 / 8) := by
  have hv : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _
  rcases hv.eq_or_lt with z | hp
  · have hz : v = 0 := by
      funext i
      have h : (v i)^2 ≤ energy v :=
        single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
      change v i = 0
      nlinarith
    subst v
    rw [risk_zero (by simp [estimate_zero, energy])]
    positivity
  rw [mul_div_assoc, two_mul]
  exact (risk_join (P := fun ω => estimate ω v ≤ (1+ε) * energy v)
    (Q := fun ω => (1-ε) * energy v ≤ estimate ω v)
    fun _ hi lo => abs_le.mpr ⟨by linarith, by linarith⟩).trans
      (add_le_add (upper v hp hε he hk) (lower v hp hε hk))

/-- All queries use the same sign matrix. Repeated vectors and the empty
family are allowed. -/
theorem simultaneous (v : Q → I → ℝ) (hε : 0 < ε) (he : ε ≤ 1) (hk : 0 < k) :
    risk (fun ω : Fin k → I → Bool =>
      ∀ q, |estimate ω (v q) - energy (v q)| ≤ ε * energy (v q)) ≤
      Fintype.card Q * (2 * Real.exp (-(k : ℝ) * ε^2 / 8)) :=
  risk_forall fun q => single (v q) hε he hk

/-- Sufficient number of rows for failure at most `δ` across `q` queries.
The minimum of one row keeps the denominator in `estimate` positive even
for an empty family. -/
def rows (q : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈8 * Real.log (2 * q / δ) / ε^2⌉₊

theorem rows_pos (q : ℕ) (ε δ : ℝ) : 0 < rows q ε δ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem tail_le {q : ℕ} (hε : 0 < ε) (hδ : 0 < δ) (hk : rows q ε δ ≤ k) :
    q * (2 * Real.exp (-(k : ℝ) * ε^2 / 8)) ≤ δ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using hδ.le
  have h : 8 * Real.log (2 * q / δ) / ε^2 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have he : 2 * q / δ ≤ Real.exp (k * ε^2 / 8) :=
    (Real.log_le_iff_le_exp (by positivity)).mp (by
      linarith [(div_le_iff₀ (by positivity : 0 < ε^2)).mp h])
  rw [neg_mul, neg_div, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv]
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith [(div_le_iff₀ hδ).mp he]

/-- Logarithmic dimension for any fixed family of vectors. -/
theorem simultaneous_le (v : Q → I → ℝ) (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ)
    (hk : rows (Fintype.card Q) ε δ ≤ k) :
    risk (fun ω : Fin k → I → Bool =>
      ∀ q, |estimate ω (v q) - energy (v q)| ≤ ε * energy (v q)) ≤ δ :=
  (simultaneous v hε he ((rows_pos _ _ _).trans_le hk)).trans (tail_le hε hδ hk)

/-- The Johnson–Lindenstrauss guarantee for squared Euclidean distances.
Equal points incur exactly zero error for every draw. -/
theorem pairwise (x : Q → I → ℝ) (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ)
    (hk : rows (Fintype.card Q ^ 2) ε δ ≤ k) :
    risk (fun ω : Fin k → I → Bool => ∀ i j,
      |energy (embed ω (x i) - embed ω (x j)) - energy (x i - x j)| ≤
        ε * energy (x i - x j)) ≤ δ := by
  have hk' : rows (Fintype.card (Q × Q)) ε δ ≤ k := by
    simpa only [Fintype.card_prod, sq] using hk
  simpa only [← map_sub, energy_embed, Prod.forall] using
    simultaneous_le (fun ij : Q × Q => x ij.1 - x ij.2) hε he hδ hk'

/-- Probabilistic method. The witness is a concrete table of signs. -/
theorem exists_embedding (x : Q → I → ℝ) (hε : 0 < ε) (he : ε ≤ 1)
    (hk : rows (Fintype.card Q ^ 2) ε (1/2) ≤ k) :
    ∃ ω : Fin k → I → Bool, ∀ i j,
      |energy (embed ω (x i) - embed ω (x j)) - energy (x i - x j)| ≤
        ε * energy (x i - x j) :=
  risk_exists ((pairwise x hε he (by norm_num) hk).trans_lt (by norm_num))

end
end MatrixAlgorithms.JL
