import Discrepancy.Surrogate

/-!
# Rational normalization by a bounded comparison search

Take S = p ∑ Aᵢ². For nonzero S the trace q is a positive rational.
Given an exact test for S ≤ t² I at a nonnegative rational t, binary
search chooses a rational lower approximation to √‖S‖. All queried
numbers use the same dyadic denominator. The comparison count is bounded
in terms of q and the matrix dimension.
-/
namespace MatrixDiscrepancy.Scale
open Matrix Normalization Binomial
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The trace gives an explicit bound on both the magnitude of the target
and its reciprocal. -/
def height (d : ℕ) (q : ℚ) : ℕ := Nat.clog 2 (max q.num.natAbs (d * q.den))

def denom (H : ℕ) := 2 ^ (H+7)
def calls (H : ℕ) := 2*H+7
def point (H j : ℕ) : ℚ := j / (denom H : ℚ)

/-- Each successor step makes one test at the midpoint of a dyadic interval.
An affirmative test keeps the lower half. -/
def bisect (test : ℚ → Bool) (H : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | k+1, j =>
    let t := j + 2^k
    bisect test H k (if test (point H t) then j else t)

def numerator (test : ℚ → Bool) (H : ℕ) := bisect test H (calls H) 0
def scale (test : ℚ → Bool) (H : ℕ) := point H (numerator test H)

theorem denom_real (H : ℕ) : (denom H : ℝ) = (2 : ℝ)^H * 128 := by
  unfold denom
  push_cast
  rw [pow_add]
  norm_num

theorem point_nonneg (H j : ℕ) : 0 ≤ point H j := by
  unfold point
  positivity

theorem bisect_spec (test : ℚ → Bool) (H : ℕ) (τ : ℝ)
    (ht : ∀ q : ℚ, 0 ≤ q → (test q = true ↔ τ ≤ q)) (k j : ℕ)
    (hl : j ≤ τ * (denom H : ℝ))
    (hu : τ * (denom H : ℝ) ≤ j + (2:ℝ)^k) :
    let n := bisect test H k j
    n ≤ τ * (denom H : ℝ) ∧ τ * (denom H : ℝ) ≤ n + (1:ℝ) := by
  induction k generalizing j with
  | zero =>
    simpa only [bisect, pow_zero] using And.intro hl hu
  | succ k ih =>
    have h := ht (point H (j + 2^k)) (point_nonneg _ _)
    have hd : (0:ℝ) < denom H := by rw [denom_real]; positivity
    unfold point at h
    push_cast at h
    rw [le_div_iff₀ hd] at h
    rw [bisect]; unfold point; push_cast
    split
    next ht' => exact ih j hl (h.mp ht')
    next ht' =>
      have hh := le_of_not_ge (mt h.mpr ht')
      apply ih
      · push_cast
        exact hh
      · rw [pow_succ] at hu
        push_cast
        linarith

/-- The dyadic scale is positive and undershoots the target by at most one percent. -/
theorem scale_spec (test : ℚ → Bool) (H : ℕ) (τ : ℝ)
    (ht : ∀ q : ℚ, 0 ≤ q → (test q = true ↔ τ ≤ q))
    (hl : 1 ≤ τ * 2^H) (hu : τ ≤ 2^H) :
    0 < (scale test H : ℝ) ∧ 99 / 100 * τ ≤ (scale test H : ℝ) ∧
    (scale test H : ℝ) ≤ τ := by
  have hd : (0:ℝ) < denom H := by rw [denom_real]; positivity
  have hlow : 128 ≤ τ * (denom H : ℝ) := by rw [denom_real, ← mul_assoc]; linarith
  have hhigh : τ * (denom H : ℝ) ≤ (2:ℝ)^calls H := by
    rw [denom_real, calls, two_mul, pow_add, pow_add]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)^H by positivity)]
  have hm := bisect_spec test H τ ht (calls H) 0 (by simpa using
    (show (0:ℝ) ≤ τ * (denom H : ℝ) by linarith)) (by simpa)
  change (numerator test H : ℝ) ≤ _ ∧ _ ≤ (numerator test H : ℝ) + 1 at hm
  unfold scale point
  push_cast
  rw [lt_div_iff₀ hd, le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨by linarith, by linarith, hm.1⟩

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]
noncomputable local instance scaleStar : CStarAlgebra (Matrix δ δ ℂ) where

/-- A log of the numerators of the actual queries to the comparison test. -/
def queries (test : ℚ → Bool) (H : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, j =>
    let t := j + 2^k
    t :: queries test H k (if test (point H t) then j else t)

theorem queries_length (test : ℚ → Bool) (H k j : ℕ) :
    (queries test H k j).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [queries, List.length_cons, ih]

/-- Cost model for the search. A test is one exact comparison of S with
the square of the rational argument times the identity. -/
def Exact (S : Matrix δ δ ℂ) (test : ℚ → Bool) : Prop :=
  ∀ q : ℚ, 0 ≤ q → (test q = true ↔ S ≤ (q:ℝ)^2 • (1 : Matrix δ δ ℂ))

theorem test_iff {S : Matrix δ δ ℂ} {test : ℚ → Bool}
    (hs : 0 ≤ S) (he : Exact S test) (q : ℚ) (hq : 0 ≤ q) :
    test q = true ↔ Real.sqrt ‖S‖ ≤ (q:ℝ) := by
  rw [he q hq, Real.sqrt_le_iff, and_iff_right (Rat.cast_nonneg.mpr hq),
    CStarAlgebra.norm_le_iff_le_algebraMap S (sq_nonneg _) hs, Algebra.algebraMap_eq_smul_one]

private theorem tr_bound {S : Matrix δ δ ℂ} (hs : 0 ≤ S) :
    S.trace.re ≤ ‖S‖ * Fintype.card δ := by
  have hu := (IsSelfAdjoint.of_nonneg hs).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hu
  have ht := (Complex.le_def.mp (Matrix.le_iff.mp hu).trace_nonneg).1
  rw [trace_sub, trace_smul, trace_one, Complex.zero_re, Complex.sub_re, Complex.smul_re,
    Complex.natCast_re, smul_eq_mul] at ht
  exact sub_nonneg.mp ht

/-- The trace and dimension give a dyadic interval containing the true scale. -/
theorem bracket {S : Matrix δ δ ℂ} {q : ℚ}
    (hs : 0 ≤ S) (hn : 0 < ‖S‖) (hq : S.trace.re = (q:ℝ)) :
    let H := height (Fintype.card δ) q
    1 ≤ Real.sqrt ‖S‖ * 2^H ∧ Real.sqrt ‖S‖ ≤ 2^H := by
  intro H
  have htr : ‖S‖ ≤ (q:ℝ) := (norm_le_trace (Matrix.nonneg_iff_posSemidef.mp hs)).trans_eq hq
  have hpos : 0 < q := Rat.cast_pos.mp (hn.trans_le htr)
  have hnum : 0 < q.num := Rat.num_pos.mpr hpos
  have hn1 : (1 : ℝ) ≤ q.num := by exact_mod_cast (show (1:ℤ) ≤ q.num from hnum)
  have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
  have hits : max q.num.natAbs (Fintype.card δ * q.den) ≤ 2^H :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have htop : (q.num:ℝ) ≤ 2^H := by
    have hh := Int.ofNat_le.mpr (max_le_iff.mp hits).1
    rw [Int.natAbs_of_nonneg hnum.le] at hh
    exact_mod_cast hh
  have hbottom : (Fintype.card δ : ℝ) * q.den ≤ 2^H := by exact_mod_cast (max_le_iff.mp hits).2
  have hone := hn1.trans htop
  constructor
  · have htr' := tr_bound hs
    rw [hq, Rat.cast_def, div_le_iff₀ (by positivity : (0:ℝ) < q.den), mul_assoc] at htr'
    have hmul := hn1.trans (htr'.trans (mul_le_mul_of_nonneg_left hbottom hn.le))
    have hh : (1:ℝ) ≤ (Real.sqrt ‖S‖ * 2 ^ H)^2 := by
      rw [mul_pow, Real.sq_sqrt hn.le]
      exact hmul.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hone]) hn.le)
    nlinarith [show 0 ≤ Real.sqrt ‖S‖ * 2^H by positivity]
  · apply Real.sqrt_le_iff.mpr
    rw [Rat.cast_def] at htr
    refine ⟨by positivity, htr.trans ?_⟩
    exact (div_le_self (by positivity) hd1).trans (htop.trans (by nlinarith only [hone]))

theorem trace_rational {S : Matrix δ δ ℂ} (hS : S ∈ gaussianRat.matrix) :
    ∃ q : ℚ, S.trace.re = (q:ℝ) := by
  have h : S.trace ∈ gaussianRat := gaussianRat.sum_mem (fun i _ => hS i i)
  obtain ⟨a, b, ha, _⟩ := h
  exact ⟨a, ha⟩

theorem variance_rational {A : ι → Matrix δ δ ℂ}
    (hA : ∀ i, A i ∈ gaussianRat.matrix) (p : ℕ) :
    (p : ℝ) • (∑ i, A i ^ 2) ∈ gaussianRat.matrix := by
  rw [← Rat.cast_natCast p]
  exact rat_smul_mem _ (gaussianRat.matrix.sum_mem fun i _ =>
    gaussianRat.matrix.pow_mem (hA i) _)

theorem normalized_rational {A : Matrix δ δ ℂ} (hA : A ∈ gaussianRat.matrix)
    (L : ℚ) : (L:ℝ)⁻¹ • both A ∈ gaussianRat.matrix := by
  rw [← Rat.cast_inv]
  apply rat_smul_mem
  intro i j
  cases i <;> cases j
  · exact hA _ _
  · exact gaussianRat.zero_mem
  · exact gaussianRat.zero_mem
  · exact gaussianRat.neg_mem (hA _ _)

/-- The two-sided normalization with the 1% slack permitted by the grid. -/
theorem variance_bound (A : ι → Matrix δ δ ℂ) (p : ℕ) {L : ℝ}
    (hL : 0 < L) (hS : 0 ≤ (p:ℝ) • (∑ i, A i ^ 2))
    (hacc : 99/100 * Real.sqrt ‖(p:ℝ) • (∑ i, A i ^ 2)‖ ≤ L) :
    (p:ℝ) • (∑ i, (L⁻¹ • both (A i)) ^ 2) ≤
      ((100/99 : ℝ)^2) • (1 : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ) := by
  let S := (p:ℝ) • (∑ i, A i ^ 2)
  have hτ : Real.sqrt ‖S‖ ≤ 100/99 * L := by
    change 99/100 * Real.sqrt ‖S‖ ≤ L at hacc
    linarith
  have hu : S ≤ (100/99 * L)^2 • (1 : Matrix δ δ ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (CStarAlgebra.norm_le_iff_le_algebraMap S (sq_nonneg _) hS).mp
      (Real.sqrt_le_iff.mp hτ).2
  have h := smul_le_smul_of_nonneg_left hu (sq_nonneg L⁻¹)
  have hs : L⁻¹ ^ 2 * ((100:ℝ)/99 * L)^2 = (100/99 : ℝ)^2 := by field_simp
  unfold S at h
  rw [smul_smul, mul_comm (L⁻¹ ^ 2), smul_smul, hs] at h
  rw [Matrix.le_iff] at h ⊢
  convert diag_psd h using 1
  ext i j
  cases i <;> cases j <;>
    simp [smul_pow, both, fromBlocks_diagonal_pow, Matrix.sum_apply, Matrix.one_apply,
      ← Finset.mul_sum, mul_assoc]

/-- Every scaled summand is a contraction. -/
theorem contraction (B : ι → Matrix δ δ ℂ) (hB : ∀ i, (B i).IsHermitian)
    {p : ℕ} (hp : 2 ≤ p)
    (hv : (p : ℝ) • (∑ i, (B i)^2) ≤ ((100/99:ℝ)^2) • (1 : Matrix δ δ ℂ))
    (i : ι) : ‖B i‖ ≤ 1 := by
  have hnn (j : ι) : 0 ≤ (B j) ^ 2 := by
    simpa only [pow_two, (hB j).eq] using (posSemidef_conjTranspose_mul_self (B j)).nonneg
  have h := (smul_le_smul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => (B j)^2) (fun j _ => hnn j) (Finset.mem_univ i))
    (Nat.cast_nonneg p (α := ℝ))).trans hv
  rw [← Algebra.algebraMap_eq_smul_one] at h
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
    (smul_nonneg (Nat.cast_nonneg _) (hnn i))).mpr h
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg p), pow_two,
    show B i * B i = (B i)ᴴ * B i by rw [(hB i).eq], l2_opNorm_conjTranspose_mul_self] at hn
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_right hp' (mul_self_nonneg ‖B i‖)]

/-- Exact signing via the binomial surrogate with a rational scale. This
reduction uses grid_signing, whose production of signs is existential. -/
theorem grid_reduction [DecidableEq ι] (A : ι → Matrix δ δ ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hRat : ∀ i, A i ∈ gaussianRat.matrix)
    (p : ℕ) (hp : 2 ≤ p) (hrank : ∀ i, 2 * (A i).rank ≤ 2^p)
    (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) (L : ℚ) (hL : 0 < (L:ℝ))
    (hacc : 99/100 * Real.sqrt ‖(p:ℝ) • (∑ i, A i ^ 2)‖ ≤ L) :
    let B := fun i => (L:ℝ)⁻¹ • both (A i)
    (∀ i, B i ∈ gaussianRat.matrix) ∧ (∀ i, ‖B i‖ ≤ 1) ∧
    (p:ℝ) • (∑ i, B i ^ 2) ≤ ((100/99:ℝ)^2) • (1 : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ) ∧
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖∑ i, (s i - z i) • A i‖ ≤ 32 * (L:ℝ) := by
  intro B
  have hB (i) : (B i).IsHermitian := both_hermitian _ (hA i) _
  have hrB (i) : (B i).rank ≤ 2 ^ p := (both_rank (A i) (L:ℝ)⁻¹).trans (hrank i)
  have hS : 0 ≤ (p:ℝ) • (∑ i, A i ^ 2) := smul_nonneg (Nat.cast_nonneg _)
    (by simpa only [pow_two] using sum_square_nonneg A hA)
  have hv := variance_bound A p hL hS hacc
  have hc := contraction B hB hp hv
  refine ⟨fun i => normalized_rational (hRat i) L, hc, hv, ?_⟩
  let m := max 1 (32 * Fintype.card ι * p)
  obtain ⟨s, hs, hb⟩ := grid_signing (m:=m) hp (by unfold m; omega)
    (le_max_right _ _) B hB hc hrB hv z hz
  refine ⟨s, hs, ?_⟩
  let w := fun i => s i - z i
  let Y := ∑ i, w i • A i
  have hYY : ((L:ℝ)⁻¹ • Y).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial]
    dsimp only [Y]
    rw [conjTranspose_sum]
    simp only [conjTranspose_smul, star_trivial, fun i => (hA i).eq]
  have hu : both ((L:ℝ)⁻¹ • Y) ≤ (32 : ℝ) • (1 : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ) := by
    unfold Y
    rw [← both_sum A w (L:ℝ)⁻¹]
    exact hb
  have ht := norm_of_both hYY hu
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, inv_mul_le_iff₀ hL] at ht
  rw [mul_comm (32:ℝ)]
  exact ht

section PolynomialTest
open Polynomial

omit [Fintype δ] in
/-- Coefficients of a product of nonnegative linear factors are nonnegative
in the complex order (hence real). -/
private theorem coeff_nonneg (f : δ → ℝ) (hf : ∀ i, f i ≤ 0) (s : Finset δ) :
    ∀ n, 0 ≤ (∏ i ∈ s, (X - C (f i : ℂ))).coeff n := by
  induction s using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    intro n
    rw [Finset.prod_insert hi, coeff_mul]
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (ih j.2)
    have hfi : (f i : ℂ) ≤ 0 := by
      simpa only [Complex.ofReal_zero] using (Complex.real_le_real.mpr (hf i))
    rw [coeff_sub, coeff_X, coeff_C]
    apply sub_nonneg.mpr
    split <;> split <;> exact le_trans (by first | exact hfi | exact le_rfl)
      (by first | exact le_rfl | exact zero_le_one)

/-- A monic polynomial with nonnegative coefficients cannot vanish
at a positive argument. Only the coefficients up to the degree matter. -/
private theorem positive_eval (P : ℂ[X]) (hP : P.Monic)
    (h : ∀ n ≤ P.natDegree, 0 ≤ P.coeff n) {y : ℂ} (hy : 0 < y) :
    0 < P.eval y := by
  rw [eval_eq_sum_range]
  refine Finset.sum_pos' ?_ ⟨P.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
  · intro n hn
    rw [Finset.mem_range] at hn
    exact mul_nonneg (h n (by omega)) (pow_nonneg hy.le _)
  · rw [hP.coeff_natDegree, one_mul]
    exact pow_pos hy _

/-- The test uses the coefficients of det(t I - A). A nonpositive
Hermitian A has only nonpositive roots, and conversely an eigenvalue
above zero would contradict positivity of the polynomial there. -/
theorem charpoly_test {A : Matrix δ δ ℂ} (ha : A.IsHermitian) :
    0 ≤ -A ↔ ∀ n ≤ Fintype.card δ, 0 ≤ A.charpoly.coeff n := by
  constructor
  · intro h n _
    have hdiag := (Matrix.nonneg_iff_posSemidef.mp h).conjTranspose_mul_mul_same
      ha.eigenvectorUnitary.val
    have hspec := ha.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hspec
    rw [← star_eq_conjTranspose, mul_neg, neg_mul, hspec,
      diagonal_neg, posSemidef_diagonal_iff] at hdiag
    have heigs : ∀ i, ha.eigenvalues i ≤ 0 := by
      intro i
      have hc : 0 ≤ -(ha.eigenvalues i : ℂ) := hdiag i
      exact Complex.real_le_real.mp (by rw [Complex.ofReal_zero]; exact neg_nonneg.mp hc)
    rw [ha.charpoly_eq]
    exact coeff_nonneg _ heigs Finset.univ n
  · intro h
    have hdiag : (-(diagonal (RCLike.ofReal ∘ ha.eigenvalues) : Matrix δ δ ℂ)).PosSemidef := by
      rw [diagonal_neg, posSemidef_diagonal_iff]
      intro i
      change 0 ≤ -(ha.eigenvalues i : ℂ)
      apply neg_nonneg.mpr
      rw [← Complex.ofReal_zero, Complex.real_le_real]
      by_contra! hy
      have hp : 0 < (ha.eigenvalues i : ℂ) := by
        exact lt_of_le_of_ne (Complex.zero_le_real.mpr hy.le)
          (Ne.symm (Complex.ofReal_ne_zero.mpr hy.ne'))
      rw [← A.charpoly_natDegree_eq_dim] at h
      have hh := positive_eval _ A.charpoly_monic h hp
      rw [ha.charpoly_eq, eval_prod] at hh
      have hv : (∏ j, (X - C (ha.eigenvalues j : ℂ) : ℂ[X]).eval (ha.eigenvalues i : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub, eval_X, eval_C, sub_self])
      exact hh.ne' hv
    have hg := hdiag.mul_mul_conjTranspose_same ha.eigenvectorUnitary.val
    have hspec := ha.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    rw [← star_eq_conjTranspose, mul_neg, neg_mul, ← hspec] at hg
    exact hg.nonneg

end PolynomialTest
end MatrixDiscrepancy.Scale
