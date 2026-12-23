import Applications.Discrepancy.Rounding.Theory.Search
import Applications.Discrepancy.Gaussian.Theory.Charpoly

/-! Initialization, dimension clipping, and the conversion of the terminal
bound into a discrepancy guarantee for the original matrices. -/
namespace MatrixDiscrepancy.Algorithm
open Matrix Binomial Normalization Scale StepCount
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]

theorem initial_bound {p : ℕ} {B : ι → Matrix δ δ ℂ} (A : ∀ i, SpectralCap (B i) p)
    (hp : 2 ≤ p) (hr : ∀ i, (B i).rank ≤ 2^p) (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    value A z (fun _ => 15) ((16:ℝ) • 1) ≤
      Fintype.card δ + 16 * (Fintype.card ι : ℝ) := by
  have hinv : ((16 : ℝ) • (1 : Matrix δ δ ℂ))⁻¹ = (1/16 : ℝ) • (1 : Matrix δ δ ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, one_mul, smul_smul]
    norm_num
  have h (i : ι) (hx : |z i| ≤ 1) :
      15 + (gap (A i) (z i) 15 ((16:ℝ) • 1))⁻¹ ≤ 16 := by
    have hm : moment p (compMat (A i)) ((16 : ℝ) • 1) ≤ 1 := by
      rw [cap_moment, hinv]
      exact initial_moment hp (A i).hermQ (A i).idemQ ((A i).rankQ.trans (hr i))
    have hx2 : z i ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg (z i)) hx 2
    have hh : (51 : ℝ) ≤ 15^2 / (4 - z i^2) := by
      rw [le_div_iff₀ (by linarith : 0 < 4 - z i^2)]
      nlinarith [sq_nonneg (z i)]
    have hg : 1 ≤ gap (A i) (z i) 15 ((16:ℝ) • 1) := by
      unfold gap
      linarith only [hh,hm]
    linarith only [inv_le_one_of_one_le₀ hg]
  apply add_le_add
  · simp only [moment, conjTranspose_one, one_mul, mul_one, pow_one, hinv,
      trace_smul, trace_one, Complex.smul_re, Complex.natCast_re, smul_eq_mul]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card δ)]
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (16:ℝ)]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i (hz i))

variable {n d r : ℕ}
def power (r d : ℕ) := max 2 (Nat.clog 2 (2 * min r d))
def limit (n d : ℕ) := 18 + 4*d + 16*n

theorem parameters (n d r : ℕ) : Budget (Fin d ⊕ Fin d) (power r d) (limit n d) := by
  have h : Nat.clog 2 (2 * min r d) ≤ 2 * min r d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  constructor
  · unfold limit; omega
  · simp only [limit, Fintype.card_sum, Fintype.card_fin]; omega
  · exact le_max_left _ _
  · unfold limit power; omega

def Goal (r : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (z : Fin n → ℚ) (s : Fin n → ℝ) :=
  (∀ i, s i = 1 ∨ s i = -1) ∧
    ‖∑ i, (s i - (z i:ℝ)) • A i‖ ≤
      32 * Real.sqrt ((max 2 (Nat.clog 2 (2*r)) : ℕ) : ℝ) * Real.sqrt ‖∑ i, A i ^ 2‖

structure Input (n d r : ℕ) where
  A : Fin n → Matrix (Fin d) (Fin d) ℂ
  herm : ∀ i, (A i).IsHermitian
  rat : ∀ i, A i ∈ gaussianRat.matrix
  rank : ∀ i, (A i).rank ≤ r
  z : Fin n → ℚ
  cube : ∀ i, |(z i : ℝ)| ≤ 1

namespace Input
variable (a : Input n d r)
def S := ((power r d):ℝ) • (∑ i, a.A i ^ 2)
theorem Spsd : 0 ≤ a.S := smul_nonneg (Nat.cast_nonneg _)
    (by simpa only [pow_two] using sum_square_nonneg a.A a.herm)
theorem Srat : a.S ∈ gaussianRat.matrix := variance_rational a.rat _
def L : ℚ := Gaussian.Exact.scaleFor a.Srat

theorem Lspec : 0 < (a.L:ℝ) ∧ 99/100 * Real.sqrt ‖a.S‖ ≤ (a.L:ℝ) ∧
    (a.S ≠ 0 → (a.L:ℝ) ≤ Real.sqrt ‖a.S‖) :=
  Gaussian.Exact.scaleFor_spec a.Srat a.Spsd

def B (i : Fin n) := (a.L:ℝ)⁻¹ • both (a.A i)
theorem hermB (i : Fin n) : (a.B i).IsHermitian := both_hermitian _ (a.herm i) _
theorem ratB (i : Fin n) : a.B i ∈ gaussianRat.matrix := normalized_rational (a.rat i) _
theorem varB : (power r d : ℝ) • (∑ i, a.B i ^ 2) ≤ ((100/99 : ℝ)^2) • 1 :=
  variance_bound a.A _ a.Lspec.1 a.Spsd a.Lspec.2.1
theorem smallB : ∀ i, ‖a.B i‖ ≤ 1 := contraction _ a.hermB (parameters n d r).order a.varB
theorem rankB (i : Fin n) : (a.B i).rank ≤ 2 ^ power r d := by
  have hh : (a.A i).rank ≤ d := by simpa using (a.A i).rank_le_card_width
  have he : 2 * min r d ≤ 2 ^ power r d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_right _ _)
  exact (both_rank (a.A i) (a.L:ℝ)⁻¹).trans
    ((Nat.mul_le_mul_left 2 (le_min (a.rank i) hh)).trans he)

theorem sound (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hle : (∑ i, s i • a.B i) ≤ (32:ℝ) • 1 + ∑ i, (a.z i:ℝ) • a.B i) :
    Goal r a.A a.z s := by
  refine ⟨hs, ?_⟩
  have hp : 0 < (power r d:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (parameters n d r).order)
  have normS : ‖a.S‖ = (power r d:ℝ) * ‖∑ i, a.A i ^ 2‖ := by
    unfold S
    rw [norm_smul, Real.norm_of_nonneg hp.le]
  by_cases hh : a.S = 0
  · rw [hh, norm_zero] at normS
    have hall := zero_variance a.A a.herm ((mul_eq_zero.mp normS.symm).resolve_left hp.ne')
    simp [hall]
  have ht := a.Lspec.2.2 hh
  rw [normS, Real.sqrt_mul hp.le] at ht
  have he : power r d ≤ max 2 (Nat.clog 2 (2*r)) :=
    max_le_max le_rfl (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (min_le_left r d)))
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr he)) (Real.sqrt_nonneg _))
  let w := fun i => s i - (a.z i:ℝ)
  let Y := ∑ i, w i • a.A i
  have hYY : ((a.L:ℝ)⁻¹ • Y).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial]
    dsimp only [Y]
    rw [conjTranspose_sum]
    simp only [conjTranspose_smul, star_trivial, fun i => (a.herm i).eq]
  have hu : both ((a.L:ℝ)⁻¹ • Y) ≤ (32:ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) := by
    unfold Y
    rw [← both_sum a.A w (a.L:ℝ)⁻¹]
    simp only [w, sub_smul, Finset.sum_sub_distrib]
    exact sub_le_iff_le_add.mpr hle
  have hL := a.Lspec.1
  have hf := norm_of_both hYY hu
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, inv_mul_le_iff₀ hL, mul_comm] at hf
  rw [mul_assoc]
  exact hf.trans (mul_le_mul_of_nonneg_left ht' (by norm_num))

def degree (n d r : ℕ) := max 1 (32 * n * power r d)

def caps (i : Fin n) : SpectralCap (a.B i) (power r d) :=
  bcap (a.B i) (a.hermB i) (a.smallB i) (degree n d r) (power r d)
    (by unfold degree; omega) (parameters n d r).order

abbrev Space := State (Fin d ⊕ Fin d) (Goal r a.A a.z) (power r d) (limit n d)

def initial : a.Space where
  I := Fin n
  enum := finCongr (Fintype.card_fin n)
  B := a.B
  herm := a.hermB
  small := a.smallB
  A := a.caps
  K := (32:ℝ) • 1 + ∑ i, (a.z i:ℝ) • a.B i
  x i := (a.z i:ℝ)
  r _ := 15
  M := (16:ℝ) • 1
  feas := initial_feasible a.caps (parameters n d r).order a.rankB
    (budget (m:=degree n d r) (parameters n d r).order (by unfold degree; omega)
      (by rw [Fintype.card_fin]; exact le_max_right _ _) a.B a.hermB a.smallB a.varB)
    _ a.cube
  size := by rw [Fintype.card_fin]; unfold limit; omega
  finish := id
  sound := a.sound

theorem start_le : a.initial.pot ≤ (limit n d : ℝ) := by
  apply (initial_bound a.caps (parameters n d r).order a.rankB _ a.cube).trans
  simp only [Fintype.card_fin, Fintype.card_sum, limit]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) d]

end Input
end
end MatrixDiscrepancy.Algorithm
