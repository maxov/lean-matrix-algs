import Applications.Discrepancy.Signing.Theory.Compression

namespace MatrixDiscrepancy
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {δ : Type} [Fintype δ] [DecidableEq δ]

/-- For every complex matrix the trace is bounded by the dimension times
the Euclidean operator norm, with no normality requirement. -/
theorem trace_op_bound (X : Matrix δ δ ℂ) :
    ‖X.trace‖ ≤ Fintype.card δ * ‖X‖ := by
  have h (i : δ) : ‖X i i‖ ≤ ‖X‖ := by
    let v := EuclideanSpace.single i (1:ℂ)
    have h0 := X.l2_opNorm_mulVec v
    have he := (PiLp.norm_apply_le ((EuclideanSpace.equiv δ ℂ).symm (X *ᵥ v)) i).trans h0
    change ‖(X *ᵥ Pi.single i 1) i‖ ≤ ‖X‖ * ‖EuclideanSpace.single i (1:ℂ)‖ at he
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one] using he
  rw [Matrix.trace]
  calc
    _ ≤ ∑ i, ‖X i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : δ, ‖X‖ := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- The difference from the identity can be bounded from the inverse equation. -/
theorem inverse_change {T : Matrix δ δ ℂ} {θ : ℝ}
    (ht : ‖T‖ ≤ θ) (hθ : θ ≤ 1 / 2) : ‖(1 + T)⁻¹ - 1‖ ≤ 2 * θ := by
  have h0 := (norm_nonneg T).trans ht
  rcases isEmpty_or_nonempty δ with he | hn
  · rw [Subsingleton.elim ((1 + T)⁻¹ - 1) 0, norm_zero]
    positivity
  have hu : IsUnit (1 + T) := by
    have hne : ‖-T‖ < 1 := by rw [norm_neg]; linarith
    simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub (-T) hne).isUnit
  let R := (1 + T)⁻¹
  have hr : (1 + T) * R = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [add_mul, one_mul] at hr
  have hdiff : R - 1 = -(T * R) := by rw [← sub_eq_zero, sub_neg_eq_add, sub_add_eq_add_sub, hr, sub_self]
  have hb : ‖R - 1‖ ≤ θ * ‖R‖ := by
    rw [hdiff, norm_neg]
    exact (norm_mul_le T R).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hc := norm_le_norm_sub_add R 1
  rw [norm_one] at hc
  have hr2 : ‖R‖ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right hθ (norm_nonneg R)]
  exact hb.trans (by rw [mul_comm 2 θ]; exact mul_le_mul_of_nonneg_left hr2 h0)

/-- Induction gives the relative bound for noncommuting powers. At each
intermediate exponent the perturbed power is at most twice the norm bound
for the unperturbed power. -/
theorem powers_change {X Y : Matrix δ δ ℂ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hd : ‖X - Y‖ ≤ 2 * θ * ‖Y‖)
    (k : ℕ) (hk : 4 * (k:ℝ) * θ ≤ 1) :
    ‖X ^ k - Y ^ k‖ ≤ 4 * (k:ℝ) * θ * ‖Y‖ ^ k := by
  rcases isEmpty_or_nonempty δ with he | hn
  · rw [Subsingleton.elim (X ^ k - Y ^ k) 0, norm_zero]
    positivity
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    have hk' : 4 * (k:ℝ) * θ ≤ 1 := by linarith
    have he := ih hk'
    have hx : ‖X ^ k‖ ≤ 2 * ‖Y‖ ^ k := by
      have hs := he.trans (mul_le_mul_of_nonneg_right hk'
        (pow_nonneg (norm_nonneg Y) k))
      linarith only [norm_le_norm_sub_add (X ^ k) (Y ^ k), hs, norm_pow_le Y k]
    have heq : X ^ (k+1) - Y ^ (k+1) = X^k * (X - Y) + (X^k - Y^k) * Y := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul, sub_add_sub_cancel]
    rw [heq]
    calc
      _ ≤ ‖X^k‖ * ‖X - Y‖ + ‖X^k - Y^k‖ * ‖Y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 2 * ‖Y‖ ^ k * (2 * θ * ‖Y‖) + (4 * (k:ℝ) * θ * ‖Y‖ ^ k) * ‖Y‖ :=
        add_le_add (mul_le_mul hx hd (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right he (norm_nonneg _))
      _ = _ := by rw [pow_succ]; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Perturbing the inverse between two fixed factors preserves a *relative*
bound. The factors may be rectangular. -/
theorem compression_change (W : Matrix ι δ ℂ) {T : Matrix ι ι ℂ} {θ : ℝ}
    (ht : ‖T‖ ≤ θ) (hθ : θ ≤ 1 / 2) :
    ‖Wᴴ * (1 + T)⁻¹ * W - Wᴴ * W‖ ≤ 2 * θ * ‖Wᴴ * W‖ := by
  rw [show Wᴴ * (1 + T)⁻¹ * W - Wᴴ * W = Wᴴ * ((1 + T)⁻¹ - 1) * W by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul], Matrix.l2_opNorm_conjTranspose_mul_self]
  calc
    _ ≤ ‖Wᴴ‖ * ‖(1 + T)⁻¹ - 1‖ * ‖W‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖Wᴴ‖ * (2 * θ) * ‖W‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inverse_change ht hθ) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

/-- The high-power estimate used for the trial radius. At a nonreal point
the perturbed matrix need not be Hermitian. Positivity is used only for
the unperturbed matrix, to compare its norm power with the original moment. -/
theorem compressed_moment_change (W : Matrix ι δ ℂ) {T : Matrix ι ι ℂ} {θ : ℝ}
    (ht : ‖T‖ ≤ θ) {k : ℕ} (hk : 1 ≤ k) (hsmall : 4 * (k:ℝ) * θ ≤ 1) :
    ‖((Wᴴ * (1 + T)⁻¹ * W) ^ k).trace - ((Wᴴ * W) ^ k).trace‖ ≤
      Fintype.card δ * (4 * (k:ℝ) * θ) * ((Wᴴ * W) ^ k).trace.re := by
  have h0 := (norm_nonneg T).trans ht
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : θ ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hk' h0]
  have he := powers_change h0 (compression_change W ht hθ) k hsmall
  have hG := norm_pow_le_trace (posSemidef_conjTranspose_mul_self W) (show 0 < k by omega)
  rw [← Matrix.trace_sub, mul_assoc]
  exact (trace_op_bound _).trans <| mul_le_mul_of_nonneg_left
    (he.trans <| mul_le_mul_of_nonneg_left hG (by positivity)) (Nat.cast_nonneg _)

/-- One block of the analytic slack estimate. The variables b and b' are
the original and perturbed scalar reserves. We permit complex perturbations.
B bounds the compressed dimension, power, and original scale. -/
theorem single_slack_change {B : ℝ} (hB : 18 ≤ B) (hd : (Fintype.card δ : ℝ) ≤ B)
    {k : ℕ} (hk : 1 ≤ k) (hkB : (k : ℝ) ≤ B)
    (W : Matrix ι δ ℂ) {T : Matrix ι ι ℂ} (ht : ‖T‖ ≤ 1 / B ^ 6)
    (hf : ((Wᴴ * W) ^ k).trace.re ≤ B ^ 2 / 75)
    {b b' : ℂ} (hb : ‖b' - b‖ ≤ 4 * B^2 * (1 / B ^ 9)) :
    ‖(b' - 25 * (1 + ((Wᴴ * (1 + T)⁻¹ * W) ^ k).trace)) -
      (b - 25 * (1 + ((Wᴴ * W) ^ k).trace))‖ < 1 / (2 * B) := by
  have h1 : 1 ≤ B := by linarith
  have hp : 0 < B := by linarith
  have h5 := pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)
  rw [pow_one] at h5
  have hsmall : 4 * (k:ℝ) * (1 / B ^ 6) ≤ 1 := by
    field_simp
    linarith [show 4 * B ≤ B ^ 6 by
      rw [pow_succ]; nlinarith]
  have hg := compressed_moment_change W ht hk hsmall
  let y := ((Wᴴ * (1 + T)⁻¹ * W) ^ k).trace
  let z := ((Wᴴ * W) ^ k).trace
  have hf0 : 0 ≤ z.re :=
    (pow_nonneg (norm_nonneg _) k).trans
      (norm_pow_le_trace (posSemidef_conjTranspose_mul_self W) (by omega))
  have hm : ‖y - z‖ ≤ B * (4 * B * (1 / B ^ 6)) * (B^2 / 75) := by
    exact hg.trans (mul_le_mul (mul_le_mul hd (by gcongr) (by positivity) hp.le)
      hf hf0 (by positivity))
  change ‖(b' - 25 * (1 + y)) - (b - 25 * (1 + z))‖ < _
  rw [show (b' - 25 * (1 + y)) - (b - 25 * (1 + z)) =
      b' - b - 25 * (y - z) by ring]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_mul, show ‖(25:ℂ)‖ = (25:ℝ) by norm_num]
  refine lt_of_le_of_lt (add_le_add hb (mul_le_mul_of_nonneg_left hm (by norm_num))) ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ B ^ 5 by positivity)]

private theorem square_change {z z' : ℂ} {R e : ℝ}
    (hz : ‖z‖ ≤ R) (h : ‖z' - z‖ ≤ 2 * e) (he : 2 * e ≤ R) :
    ‖z'^2 - z^2‖ ≤ 6 * R * e := by
  have hr : 0 ≤ R := (norm_nonneg _).trans hz
  have he0 : 0 ≤ e := by linarith [norm_nonneg (z' - z)]
  have hadd : ‖z' + z‖ ≤ 3 * R := by
    linarith [norm_add_le z' z, norm_le_norm_sub_add z' z]
  rw [sq_sub_sq, norm_mul]
  nlinarith [mul_le_mul hadd h (norm_nonneg (z' - z)) (by positivity : 0 ≤ 3 * R)]

/-- The scalar reserve stays away from poles and changes by at most the
amount used in the preceding slack estimate, including for complex x', r'. -/
theorem reserve_change {B : ℝ} (hB : 18 ≤ B) {x r x' r' : ℂ}
    (hx : ‖x‖ ≤ 1) (hr : ‖r‖ ≤ B)
    (hdx : ‖x' - x‖ ≤ 2 * (1 / B^9)) (hdr : ‖r' - r‖ ≤ 2 * (1 / B^9)) :
    2 ≤ ‖4 - x'^2‖ ∧
    ‖r'^2 / (4 - x'^2) - r^2 / (4 - x^2)‖ ≤ 4 * B^2 * (1 / B^9) := by
  have hp : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have he : 6 * (1 / B^9) ≤ 1 := by
    have h9 := pow_le_pow_right₀ hb1 (by decide : 1 ≤ 9)
    rw [pow_one] at h9
    field_simp
    linarith
  have hx2 := square_change hx hdx (by linarith)
  have hr2 := square_change hr hdr (by linarith)
  have h0 : 3 ≤ ‖4 - x^2‖ := by
    have h := norm_le_norm_sub_add (4:ℂ) (x ^ 2)
    rw [show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow] at h
    nlinarith [norm_nonneg x]
  have h1 : 2 ≤ ‖4 - x'^2‖ := by
    have h := norm_le_norm_sub_add (4 - x^2) (4 - x'^2)
    rw [sub_sub_sub_cancel_left] at h
    linarith
  refine ⟨h1, ?_⟩
  have hxne : 4 - x^2 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hxne' : 4 - x'^2 ≠ 0 := norm_pos_iff.mp (by linarith)
  let b := r^2 / (4 - x^2)
  have hb : ‖b‖ ≤ B^2 / 3 := by
    unfold b
    rw [norm_div, norm_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hr 2) (by norm_num) h0
  have heq : r'^2 / (4 - x'^2) - b = ((r'^2 - r^2) + b * (x'^2 - x^2)) / (4 - x'^2) := by
    unfold b
    field_simp
    ring
  rw [heq, norm_div, div_le_iff₀ (by linarith : 0 < ‖4 - x'^2‖)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine le_trans (add_le_add hr2 (mul_le_mul hb hx2 (norm_nonneg _) (by positivity))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right (show B ≤ B ^ 2 by nlinarith)
    (show 0 ≤ 1 / B ^ 9 by positivity)]

/-- At the audit radius, the perturbed slack of a single block stays
nonzero, and the reciprocal grows by a factor of at most two. The bound on
T is the hypothesis on the normalized change in the matrix margin. -/
theorem reciprocal_slack_bound {B : ℝ} (hB : 18 ≤ B) (hd : (Fintype.card δ : ℝ) ≤ B)
    {k : ℕ} (hk : 1 ≤ k) (hkB : (k : ℝ) ≤ B)
    (W : Matrix ι δ ℂ) {T : Matrix ι ι ℂ} (ht : ‖T‖ ≤ 1 / B ^ 6)
    (hf : ((Wᴴ * W) ^ k).trace.re ≤ B ^ 2 / 75)
    {x r x' r' : ℂ} (hx : ‖x‖ ≤ 1) (hr : ‖r‖ ≤ B)
    (hdx : ‖x' - x‖ ≤ 2 * (1 / B^9)) (hdr : ‖r' - r‖ ≤ 2 * (1 / B^9))
    (hg : 1 / B ≤ ‖r^2 / (4 - x^2) - 25 * (1 + ((Wᴴ * W) ^ k).trace)‖) :
    let g := r^2 / (4 - x^2) - 25 * (1 + ((Wᴴ * W) ^ k).trace)
    let g' := r'^2 / (4 - x'^2) - 25 * (1 + ((Wᴴ * (1 + T)⁻¹ * W) ^ k).trace)
    g' ≠ 0 ∧ ‖g'⁻¹‖ ≤ 2 * ‖g⁻¹‖ := by
  intro g g'
  have hp : 0 < B := by linarith
  have h0 : 0 < ‖g‖ := lt_of_lt_of_le (by positivity) hg
  have he : ‖g' - g‖ < 1 / (2 * B) :=
    single_slack_change hB hd hk hkB W ht hf (reserve_change hB hx hr hdx hdr).2
  have hh : ‖g‖ ≤ 2 * ‖g'‖ := by
    have h := norm_le_norm_sub_add g g'
    rw [norm_sub_rev g g'] at h
    rw [show 1 / (2 * B) = (1 / B) / 2 by ring] at he
    change 1 / B ≤ ‖g‖ at hg
    linarith
  have h1 : 0 < ‖g'‖ := by linarith
  rw [norm_inv, norm_inv]
  refine ⟨norm_pos_iff.mp h1, ?_⟩
  field_simp
  rwa [mul_comm _ 2]

end MatrixDiscrepancy
