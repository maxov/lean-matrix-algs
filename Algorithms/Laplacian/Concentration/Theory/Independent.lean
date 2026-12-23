import Algorithms.Laplacian.Concentration.Theory.EdgeExponential
import Foundations.Probability.Uniform

/-!
# Independent positive matrix samples

The trace step used for random elimination also works for sampling with
replacement from a fixed weighted distribution. The sample matrices include
their normalization by the draw count. Testing both signs controls all
quadratic forms on a single event, including when the mean is singular.
-/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
open Matrix Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor RAMLib.Random
noncomputable section
variable {n k : ℕ} {ι : Type} [Fintype ι] {μ : ι → ℝ} {Z : ι → Mat n}
  {s t ε r : ℝ}

private theorem independent_mgf (nn : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r) (sym : ∀ i, (Z i).IsHermitian)
    (thin : ∀ i, Band (1/r) (Z i)) (k : ℕ) {H : Mat n} (base : H.IsHermitian) :
    Batch.law μ k (fun w => phi (H + ∑ j, adjusted s (Z (w j)) (meanMat μ Z))) ≤ phi H := by
  induction k generalizing H with
  | zero => simp
  | succ k ih =>
    rw [Batch.cons]
    refine le_trans ?_ (edge_mgf nn total hs large sym thin base)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (nn i)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
    exact ih (base.add ((sym_smul (sym i) s).sub (sym_smul (mean_herm μ sym) _)))

private def tilt (μ : ι → ℝ) (Z : ι → Mat n) (s t : ℝ) (w : Fin k → ι) :=
  ∑ j, adjusted s ((4*t) • Z (w j)) (meanMat μ (fun i => (4*t) • Z i))

private theorem tilt_herm (sym : ∀ i, (Z i).IsHermitian) (w : Fin k → ι) :
    (tilt μ Z s t w).IsHermitian := by
  unfold IsHermitian tilt
  rw [conjTranspose_sum]
  exact sum_congr rfl fun j _ => ((sym_smul (sym_smul (sym (w j)) _) _).sub
    (sym_smul (mean_herm μ (fun i => sym_smul (sym i) _)) _)).eq

private theorem tilt_quad (w : Fin k → ι) (v : Vec n) :
    quad (tilt μ Z s t w) v =
      4*t*s * ((∑ j, quad (Z (w j)) v) - k * quad (meanMat μ Z) v) -
      t * (k * quad (meanMat μ Z) v) := by
  have eq : quad (meanMat μ (fun i => (4*t) • Z i)) v = 4*t * quad (meanMat μ Z) v := by
    rw [← mean_quad, ← mean_quad, mul_sum]
    exact sum_congr rfl fun i _ => by rw [quad_smul, mul_left_comm]
  have add (A : Fin k → Mat n) : quad (∑ j, A j) v = ∑ j, quad (A j) v := by
    simp only [quad, sum_mulVec, dotProduct_sum]
  simp only [tilt, add]
  simp only [adjusted, quad_sub, quad_smul, eq, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem tilt_bound (nn : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (sym : ∀ i, (Z i).IsHermitian) (ht : 0 < t) (hs : 1 ≤ |s|)
    (thin : ∀ i, Band (1 / (64*t*s^2)) (Z i)) (k : ℕ) :
    Batch.law μ k (fun w => phi (tilt μ Z s t w)) ≤ n := by
  have sp : 0 < s^2 := by nlinarith only [hs, sq_abs s]
  have scaled (i : ι) : Band (1 / (16*s^2)) ((4*t) • Z i) := by
    intro v
    rw [quad_smul]
    refine ⟨mul_nonneg (by positivity) (thin i v).1, ?_⟩
    refine (mul_le_mul_of_nonneg_left (thin i v).2 (by positivity : 0 ≤ 4*t)).trans_eq ?_
    rw [← mul_assoc, show 4*t * (1 / (64*t*s^2)) = 1 / (16*s^2) by field_simp; ring]
  simpa only [zero_add, phi_zero, tilt] using independent_mgf nn total hs le_rfl
    (fun i => sym_smul (sym i) (4*t)) scaled k (show (0 : Mat n).IsHermitian from isHermitian_zero)

/-- A finite matrix Chernoff bound. If the expected sum is at most the
identity and each draw is at most ε²/(16t) times the identity, then with
failure probability at most 2n exp(−t) the error is at most ε in operator
norm. The same draw controls every test vector. -/
theorem independent_tail (nn : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (sym : ∀ i, (Z i).IsHermitian) (ht : 0 < t) (he : 0 < ε) (small : ε ≤ 1/2)
    (thin : ∀ i, Band (ε^2 / (16*t)) (Z i))
    (mean : ∀ v, k * quad (meanMat μ Z) v ≤ v ⬝ᵥ v) :
    Batch.law μ k (fun w => miss (∀ v, |(∑ j, quad (Z (w j)) v) -
      k * quad (meanMat μ Z) v| ≤ ε * (v ⬝ᵥ v))) ≤ 2 * n / Real.exp t := by
  let a := 1 / (2*ε)
  have ha : 1 ≤ a := (one_le_div (by positivity)).mpr (by linarith)
  have hp : 0 < a := by linarith
  have hscale : 1 / (64*t*a^2) = ε^2 / (16*t) := by unfold a; field_simp; ring
  have pos := tilt_bound nn total sym ht (ha.trans (le_abs_self a))
    (by rw [hscale]; exact thin) k
  have neg := tilt_bound nn total sym ht (s := -a) (by rw [abs_neg]; exact ha.trans (le_abs_self _))
    (by rw [neg_sq, hscale]; exact thin) k
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [two_mul]
  refine le_trans ?_ (add_le_add pos neg)
  unfold Batch.law
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => nn _)
  simp only [miss]
  split
  · rw [zero_mul]
    exact add_nonneg (nonneg _) (nonneg _)
  next bad =>
    rw [one_mul]
    push Not at bad
    obtain ⟨v, hv⟩ := bad
    have control := mul_le_mul_of_nonneg_left (mean v) ht.le
    have scale : 4*t*a*ε = 2*t := by unfold a; field_simp; ring
    have hp' : 0 < 4*t*a := by positivity
    rcases lt_abs.mp hv with hi|lo
    · refine (detects (tilt_herm sym w) v ?_).trans (le_add_of_nonneg_right (nonneg _))
      rw [tilt_quad]
      have high := mul_lt_mul_of_pos_left hi hp'
      rw [← mul_assoc, scale] at high
      linarith only [control, high]
    refine (detects (tilt_herm sym w) v ?_).trans (le_add_of_nonneg_left (nonneg _))
    rw [tilt_quad]
    have low := mul_lt_mul_of_pos_left lo hp'
    rw [← mul_assoc, scale] at low
    linarith only [control, low]

end
end GraphAlgorithms.Elim.MGF
