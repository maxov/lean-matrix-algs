import Applications.Discrepancy.Surrogate.Theory.Binomial
import Applications.Discrepancy.Curvature.Theory.Clip

/-!
# The binomial pieces as matrix polynomials

The polynomial formula evaluates a spectral multiplier without computing an
eigenbasis. The support projection removes the spurious variance on the kernel.
Each piece and each rational linear combination remains Gaussian rational if
the two input matrices have Gaussian rational entries.
-/

namespace MatrixDiscrepancy.Binomial

open Matrix Clip
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {δ : Type} [Fintype δ] [DecidableEq δ]

noncomputable section

/-- Matrix weight of the grid point k for a grid of size m + 1. -/
def piece (B Q : Matrix δ δ ℂ) (m k : ℕ) :=
  let T := (1 / 2 : ℝ) • (1 + B)
  (m.choose k : ℝ) • (Q * T^k * (1 - T)^(m-k))

private theorem basis_pow (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (n : ℕ) :
    inBasis V (f ^ n) = (inBasis V f) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, inBasis_one]
  | succ n ih => rw [pow_succ, pow_succ, inBasis_mul, ih]

theorem piece_eq (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ) (m k : ℕ) :
    piece (inBasis V f) (inBasis V (support f)) m k =
      inBasis V (fun i => support f i * mass m k (f i)) := by
  let q : δ → ℝ := fun i => (1 + f i) / 2
  have hq : (1/2 : ℝ) • (1 + inBasis V f) = inBasis V q := by
    rw [← inBasis_one V, ← map_add, ← map_smul]
    apply congrArg
    ext1 i
    simp only [q, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul]
    ring
  have hqc : 1 - inBasis V q = inBasis V (1 - q) := by rw [map_sub, inBasis_one]
  unfold piece
  dsimp only
  rw [hq, hqc, ← basis_pow, ← basis_pow, ← inBasis_mul, ← inBasis_mul, ← map_smul]
  apply congrArg
  ext1 i
  simp only [mass, q, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
    Pi.one_apply, smul_eq_mul]
  ring

/-- A linear combination of pieces is exactly the kernel-masked expectation of
its coefficient function under the corresponding scalar binomial law. -/
theorem weighted_pieces_eq (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ)
    (m : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m+1), c k • piece (inBasis V f) (inBasis V (support f)) m k) =
      inBasis V (fun i => support f i *
        ∑ k ∈ Finset.range (m+1), mass m k (f i) * c k) := by
  simp_rw [piece_eq, ← map_smul, ← map_sum]
  apply congrArg
  ext1 i
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-- Complex numbers with rational real and imaginary parts. -/
def gaussianRat : Subring ℂ where
  carrier := {z | ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ)}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro z w ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a+c, b+d, by simp [ha, hb, hc, hd]⟩
  neg_mem' := by
    rintro z ⟨a, b, ha, hb⟩
    exact ⟨-a, -b, by simp [ha, hb]⟩
  mul_mem' := by
    rintro z w ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a*c - b*d, a*d + b*c, by simp [ha, hb, hc, hd, Complex.mul_re, Complex.mul_im]⟩

theorem rat_smul_mem {B : Matrix δ δ ℂ} (q : ℚ) (hB : B ∈ gaussianRat.matrix) :
    (q : ℝ) • B ∈ gaussianRat.matrix := by
  intro i j
  rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ratCast]
  exact gaussianRat.mul_mem ⟨q, 0, by simp⟩ (hB i j)

theorem piece_rational {B Q : Matrix δ δ ℂ}
    (hB : B ∈ gaussianRat.matrix) (hQ : Q ∈ gaussianRat.matrix) (m k : ℕ) :
    piece B Q m k ∈ gaussianRat.matrix := by
  let R : Subring (Matrix δ δ ℂ) := gaussianRat.matrix
  have hT : (1/2 : ℝ) • (1 + B) ∈ R := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      rat_smul_mem (1/2 : ℚ) (R.add_mem R.one_mem hB)
  have h := R.mul_mem (R.mul_mem hQ (R.pow_mem hT k))
    (R.pow_mem (R.sub_mem R.one_mem hT) (m-k))
  simpa only [piece, Rat.cast_natCast] using rat_smul_mem (m.choose k : ℚ) h

theorem weighted_pieces_rational {B Q : Matrix δ δ ℂ}
    (hB : B ∈ gaussianRat.matrix) (hQ : Q ∈ gaussianRat.matrix) (m : ℕ) (c : ℕ → ℚ) :
    (∑ k ∈ Finset.range (m+1), (c k : ℝ) • piece B Q m k) ∈ gaussianRat.matrix :=
  sum_mem (fun k _ => rat_smul_mem (c k) (piece_rational hB hQ m k))

/-- Rational inputs and rational state coordinates suffice for evaluating the
cap and both of its chosen slopes directly as matrix sums. -/
theorem cap_and_slopes_rational {B Q : Matrix δ δ ℂ}
    (hB : B ∈ gaussianRat.matrix) (hQ : Q ∈ gaussianRat.matrix)
    (m p : ℕ) (x r : ℚ) :
    (∑ k ∈ Finset.range (m+1), cap p x r (grid m k) • piece B Q m k) ∈ gaussianRat.matrix ∧
    (∑ k ∈ Finset.range (m+1), slope p x r (grid m k) • piece B Q m k) ∈ gaussianRat.matrix ∧
    (∑ k ∈ Finset.range (m+1), ((p : ℝ) * slope p x r (grid m k) ^ 2) •
      piece B Q m k) ∈ gaussianRat.matrix := by
  let q (k : ℕ) : ℚ := 2 * k / m - 1
  let l (k : ℕ) := x * q k + p * r * (q k)^2
  let d (k : ℕ) := if l k ≤ |q k| then q k else 0
  have hg (k : ℕ) : (q k : ℝ) = grid m k := by simp [q, grid]
  have hl (k : ℕ) : (l k : ℝ) = x * grid m k + p * (r : ℝ) * (grid m k)^2 := by
    simp [l, hg]
  have hc (k : ℕ) : ((min (l k) |q k| : ℚ) : ℝ) = cap p x r (grid m k) := by
    rw [Rat.cast_min, Rat.cast_abs, hl, hg, cap]
  have hd (k : ℕ) : (d k : ℝ) = slope p x r (grid m k) := by
    unfold d slope
    rw [← hl, ← hg, ← Rat.cast_abs]
    by_cases h : l k ≤ |q k| <;> simp only [Rat.cast_le, h, ite_true, ite_false, Rat.cast_zero]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hc] using weighted_pieces_rational hB hQ m (fun k => min (l k) |q k|)
  · simpa only [hd] using weighted_pieces_rational hB hQ m d
  · refine sum_mem fun k _ => ?_
    have heq : (((p : ℚ) * (d k)^2 : ℚ) : ℝ) = (p : ℝ) * slope p x r (grid m k)^2 := by
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, hd]
    rw [← heq]
    exact rat_smul_mem _ (piece_rational hB hQ m k)

/-- Exact matrix reconstruction and the variance contributed by the grid. -/
theorem piece_moments (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ)
    (m : ℕ) (hm : 0 < m) :
    let B := inBasis V f
    let Q := inBasis V (support f)
    (∑ k ∈ Finset.range (m+1), piece B Q m k) = Q ∧
    (∑ k ∈ Finset.range (m+1), grid m k • piece B Q m k) = B ∧
    (∑ k ∈ Finset.range (m+1), (grid m k)^2 • piece B Q m k) =
      B^2 + (m : ℝ)⁻¹ • (Q - B^2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_smul, mul_one, mass_sum] using
      weighted_pieces_eq V f m (fun _ => 1)
  · rw [weighted_pieces_eq]
    apply congrArg
    ext1 i
    rw [(moments m (f i) hm).2.1]
    by_cases h : f i = 0
    · simp [h]
    · rw [support_one h, one_mul]
  · rw [weighted_pieces_eq V f m (fun k => (grid m k)^2),
      ← basis_pow, ← map_sub, ← map_smul, ← map_add]
    apply congrArg
    ext1 i
    rw [(moments m (f i) hm).2.2]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : f i = 0
    · simp [support_zero h, h]
    · rw [support_one h]
      ring

end
end MatrixDiscrepancy.Binomial
