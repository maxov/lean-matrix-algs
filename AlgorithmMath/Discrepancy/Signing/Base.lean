import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace MatrixDiscrepancy

open scoped Matrix.Norms.L2Operator

/-- The precise existence goal from the lecture, using the Euclidean operator
norm on complex matrices. The proof is MatrixDiscrepancy.signing in the Existence module. -/
def SigningBound : Prop :=
  ∀ (n d r : ℕ), 1 ≤ r →
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).rank ≤ r) →
  ∀ z : Fin n → ℝ, (∀ i, |z i| ≤ 1) →
    let p := max 2 (Nat.clog 2 (2 * r))
    let σ := Real.sqrt ‖∑ i, (A i) ^ 2‖
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖∑ i, (s i - z i) • A i‖ ≤ 32 * Real.sqrt p * σ

end MatrixDiscrepancy


/-! The mixed trace estimate in the proof of the inverse moment bound.
Pairing the two ordered indices avoids fractional powers and division by eigenvalues.
-/

namespace MatrixDiscrepancy

variable {ι : Type*} [Fintype ι]

/-- The scalar inequality in an eigenbasis. The index set can be empty, and
zero eigenvalues are allowed even at the endpoint exponents. -/
theorem mixed_sum_le (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (w : ι → ι → ℝ) (hw : ∀ i b, 0 ≤ w i b) (hsymm : ∀ i b, w i b = w b i)
    (j l : ℕ) :
    (∑ i, ∑ b, x i ^ j * x b ^ l * w i b) ≤ ∑ i, ∑ b, x i ^ (j + l) * w i b := by
  let f (i b : ι) := x i ^ j * x b ^ l * w i b
  let g (i b : ι) := x i ^ (j + l) * w i b
  have pair (i b : ι) : f i b + f b i ≤ g i b + g b i := by
    have h : 0 ≤ (x i ^ j - x b ^ j) * (x i ^ l - x b ^ l) := by
      rcases le_total (x b) (x i) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx b) hle j))
          (sub_nonneg.mpr (pow_le_pow_left₀ (hx b) hle l))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (hx i) hle j))
          (sub_nonpos.mpr (pow_le_pow_left₀ (hx i) hle l))
    dsimp only [f, g]
    rw [hsymm b i, pow_add, pow_add]
    linarith only [mul_nonneg h (hw i b)]
  have twice (a : ι → ι → ℝ) :
      (∑ i, ∑ b, (a i b + a b i)) = 2 * ∑ i, ∑ b, a i b := by
    simp only [Finset.sum_add_distrib, two_mul]
    exact congrArg (_ + ·) (Finset.sum_comm)
  have total : (∑ i, ∑ b, (f i b + f b i)) ≤ ∑ i, ∑ b, (g i b + g b i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => pair i b
  rw [twice f, twice g] at total
  exact le_of_mul_le_mul_left total (by norm_num)

/-- In a Hermitian matrix the squared norms of opposite entries are equal. -/
theorem hermitian_mixed_sum_le (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (T : Matrix ι ι ℂ) (hT : T.IsHermitian) (j l : ℕ) :
    (∑ i, ∑ b, x i ^ j * x b ^ l * ‖T i b‖ ^ 2) ≤
      ∑ i, ∑ b, x i ^ (j + l) * ‖T i b‖ ^ 2 := by
  refine mixed_sum_le x hx (fun i b ↦ ‖T i b‖ ^ 2) (fun _ _ ↦ sq_nonneg _) ?_ j l
  intro i b
  rw [← hT.apply i b, norm_star]

end MatrixDiscrepancy

/-! ## Unitary change of basis -/
namespace MatrixDiscrepancy

open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_rotate (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ (star U) A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_star_apply, trace_mul_cycle, ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul]

private lemma trace_formula (x : ι → ℝ) (T : Matrix ι ι ℂ) (hT : T.IsHermitian)
    (j l : ℕ) :
    ((diagonal (fun i => (x i : ℂ)) ^ j * T *
       diagonal (fun i => (x i : ℂ)) ^ l * T).trace).re =
    ∑ i, ∑ b, x i ^ j * x b ^ l * ‖T i b‖ ^ 2 := by
  rw [diagonal_pow, diagonal_pow, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_diagonal, diagonal_mul, Pi.pow_apply, Pi.pow_apply]
  rw [← hT.apply b i, Complex.star_def]
  rw [mul_right_comm _ (T i b), mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The mixed trace bound for arbitrary positive semidefinite S and Hermitian T.
The two matrices need not commute and S need not be invertible. -/
theorem mixed_trace_le (S T : Matrix ι ι ℂ) (hS : S.PosSemidef) (hT : T.IsHermitian)
    (j l : ℕ) :
    (S ^ j * T * S ^ l * T).trace.re ≤ (S ^ (j + l) * T ^ 2).trace.re := by
  let U := hS.1.eigenvectorUnitary
  let x := hS.1.eigenvalues
  have hdiag : Unitary.conjStarAlgAut ℂ _ (star U) S = diagonal (fun i => (x i : ℂ)) :=
    hS.1.conjStarAlgAut_star_eigenvectorUnitary
  have hherm : (Unitary.conjStarAlgAut ℂ _ (star U) T).IsHermitian := by
    rw [Unitary.conjStarAlgAut_star_apply]
    exact isHermitian_conjTranspose_mul_mul U.val hT
  rw [← trace_rotate U (S ^ j * T * S ^ l * T), ← trace_rotate U (S ^ (j+l) * T ^ 2)]
  simp only [map_mul, map_pow, hdiag]
  rw [trace_formula x _ hherm]
  have h := trace_formula x _ hherm (j + l) 0
  rw [pow_zero, mul_one, mul_assoc, ← sq] at h
  rw [h]
  simpa only [pow_zero, mul_one] using
    hermitian_mixed_sum_le x hS.eigenvalues_nonneg _ hherm j l

end MatrixDiscrepancy

/-! ## Differentiation of noncommuting powers -/
namespace MatrixDiscrepancy
open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_deriv {A : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} {t : ℝ}
    (h : HasDerivAt A D t) :
    HasDerivAt (fun s => (A s).trace.re) D.trace.re t := by
  let L := Complex.reCLM.comp (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t h

/-- Cyclicity turns the product rule for a noncommutative power into a single term. -/
theorem trace_pow_deriv {A : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} {t : ℝ}
    (h : HasDerivAt A D t) (n : ℕ) :
    HasDerivAt (fun s => (A s ^ (n+1)).trace.re)
      (((n+1 : ℕ) : ℝ) * (A t ^ n * D).trace.re) t := by
  have hd := trace_deriv (h.fun_pow' (n+1))
  rw [trace_sum, Complex.re_sum] at hd
  have eq : ∀ i ∈ Finset.range (n+1),
      (A t ^ ((n+1).pred - i) * D * A t ^ i).trace.re =
      (A t ^ n * D).trace.re := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [trace_mul_cycle, ← pow_add, show i + ((n+1).pred - i) = n by simp only [Nat.pred_eq_sub_one]; omega]
  rw [Finset.sum_congr rfl eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hd
  exact hd

/-- A second derivative bound for a matrix curve with A(0) = S and A'(0) = S T.
The acceleration E is arbitrary. There is no commutativity assumption. -/
theorem trace_second_bound (S T E : Matrix ι ι ℂ) (hS : S.PosSemidef)
    (hT : T.IsHermitian) (A D : ℝ → Matrix ι ι ℂ)
    (hA : A 0 = S) (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt A (D t) t)
    (hD : D 0 = S * T) (hDD : HasDerivAt D E 0) (n : ℕ) :
    ∃ a : ℝ, HasDerivAt (deriv (fun t => (A t ^ (n+1)).trace.re)) a 0 ∧
      a ≤ ((n+1 : ℕ) : ℝ) * (n * (S ^ (n+1) * T ^ 2).trace.re + (S ^ n * E).trace.re) := by
  have heq : deriv (fun t => (A t ^ (n+1)).trace.re) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ((n+1 : ℕ) : ℝ) * (A t ^ n * D t).trace.re := by
    filter_upwards [h] with t ht
    exact (trace_pow_deriv ht n).deriv
  have hh := (trace_deriv ((h.self_of_nhds.fun_pow' n).fun_mul hDD)).const_mul
    ((n+1 : ℕ) : ℝ)
  refine ⟨_, hh.congr_of_eventuallyEq heq, ?_⟩
  rw [hA, hD, trace_add, Complex.add_re, Finset.sum_mul, trace_sum, Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add_left
  conv_rhs => rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← mul_assoc (S ^ _) S T, ← pow_succ, ← mul_assoc _ S T,
      mul_assoc _ (S ^ i) S, ← pow_succ]
  have hle := mixed_trace_le S T hS hT (n.pred - i + 1) (i + 1)
  rw [show n.pred - i + 1 + (i+1) = n+1 by simp only [Nat.pred_eq_sub_one]; omega] at hle
  simpa only [Finset.card_range] using hle

end MatrixDiscrepancy

/-! ## Second derivatives of inverse moments -/
namespace MatrixDiscrepancy

open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized trace lemma for curved paths through the identity.

The sign convention is M' = -U, U(0) = T and U'(0) = -W, so that M''(0) = W.
The operator S may be singular. Only the matrix being inverted needs to be a unit,
which follows locally from M(0) = 1. Here k = n + 1. -/
theorem curved_inverse_moment_bound (S T W : Matrix ι ι ℂ) (hS : S.PosSemidef)
    (hT : T.IsHermitian) (M U : ℝ → Matrix ι ι ℂ) (hM : M 0 = 1)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt M (-U t) t)
    (hU : U 0 = T) (hW : HasDerivAt U (-W) 0) (n : ℕ) :
    let f := fun t : ℝ => ((S * Ring.inverse (M t)) ^ (n+1)).trace.re
    HasDerivAt f (((n+1 : ℕ) : ℝ) * (S ^ (n+1) * T).trace.re) 0 ∧
    ∃ a : ℝ, HasDerivAt (deriv f) a 0 ∧
      a ≤ (n + 1 : ℝ) * ((n + 2) * (S ^ (n+1) * T ^ 2).trace.re -
        (S ^ (n+1) * W).trace.re) := by
  let R := fun t => Ring.inverse (M t)
  let A := fun t => S * R t
  let D := fun t => S * (R t * U t * R t)
  have r0 : R 0 = 1 := by simp [R, hM]
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (M t) :=
    h.self_of_nhds.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by simp [hM]))
  have hR : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt R (R t * U t * R t) t := by
    filter_upwards [hu, h] with t ht hm
    have hi : HasFDerivAt Ring.inverse _ (M t) :=
      hasFDerivAt_ringInverse (𝕜 := ℝ) ht.unit
    simpa [R, ← Ring.inverse_unit ht.unit, ht.unit_spec, Function.comp_def] using
      hi.comp_hasDerivAt t hm
  have dR : HasDerivAt R T (0 : ℝ) := by simpa [r0, hU] using hR.self_of_nhds
  have hA : A 0 = S := by simp [A, r0]
  have hD : D 0 = S * T := by simp [D, r0, hU]
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt A (D t) t := by
    filter_upwards [hR] with t ht
    exact ht.const_mul S
  have hDD : HasDerivAt D (S * ((T ^ 2 + -W) + T ^ 2)) 0 := by
    simpa only [D, r0, hU, one_mul, mul_one, pow_two] using
      ((dR.fun_mul hW).fun_mul dR).const_mul S
  constructor
  · have h1 := trace_pow_deriv hd.self_of_nhds n
    rw [hA, hD, ← mul_assoc, ← pow_succ] at h1
    exact h1
  · obtain ⟨a, ha, hb⟩ := trace_second_bound S T _ hS hT A D hA hd hD hDD n
    refine ⟨a, ha, hb.trans (le_of_eq ?_)⟩
    rw [← mul_assoc (S ^ n) S, ← pow_succ]
    simp only [mul_add, mul_neg, trace_add, trace_neg, Complex.add_re, Complex.neg_re]
    push_cast
    ring

/-- The affine specialization on lecture p. 11, with both derivatives supplied.
For f(t) = Re tr[(S (I - t T)⁻¹)^k], f''(0) ≤ k(k+1) Re tr(S^k T²). -/
theorem inverse_moment_bound (S T : Matrix ι ι ℂ) (hS : S.PosSemidef)
    (hT : T.IsHermitian) (n : ℕ) :
    let f := fun t : ℝ => ((S * Ring.inverse (1 - t • T)) ^ (n+1)).trace.re
    HasDerivAt f (((n+1 : ℕ) : ℝ) * (S ^ (n+1) * T).trace.re) 0 ∧
    ∃ a : ℝ, HasDerivAt (deriv f) a 0 ∧
      a ≤ (n + 1 : ℝ) * (n + 2) * (S ^ (n+1) * T ^ 2).trace.re := by
  have ha (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s • T) (-T) t := by
    simpa using (((hasDerivAt_id' t).smul_const T).hasFDerivAt.const_sub 1).hasDerivAt
  have hz : HasDerivAt (fun _ : ℝ => T) (-(0 : Matrix ι ι ℂ)) 0 := by
    simpa only [neg_zero] using (hasDerivAt_const (0 : ℝ) T)
  have res := curved_inverse_moment_bound S T 0 hS hT (fun t => 1 - t • T)
    (fun _ => T) (by simp) (Eventually.of_forall ha) rfl hz n
  simpa only [mul_zero, trace_zero, Complex.zero_re, sub_zero, mul_assoc] using res

end MatrixDiscrepancy

/-! ## Selecting a projected column -/

namespace MatrixDiscrepancy

open Matrix

variable {ι : Type*} [Fintype ι] {P R : Matrix ι ι ℝ}

/-- Orthogonal compression cannot increase the trace of a positive semidefinite
operator. Both the projector and the operator are given in rescaled coordinates. -/
theorem compressed_trace_le (hR : R.PosSemidef) (hP : P.IsHermitian)
    (hPP : P * P = P) : (P * R * P).trace ≤ R.trace := by
  classical
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have h := (hR.conjTranspose_mul_mul_same (1 - P)).trace_nonneg
  rw [hQ.eq, trace_mul_cycle, hQQ, sub_mul, one_mul, trace_sub] at h
  rw [trace_mul_cycle, hPP]
  exact sub_nonneg.mp h

/-- At least one projected coordinate vector has positive squared length
and its quadratic cost is at most 1/32 times that squared length. -/
theorem projected_column (hR : R.PosSemidef) (hP : P.IsHermitian) (hPP : P * P = P)
    (hpos : 0 < P.trace) (hbudget : R.trace ≤ P.trace / 32) :
    ∃ i, 0 < P i i ∧ (P * R * P) i i ≤ P i i / 32 := by
  classical
  have hcost : (P * R * P).PosSemidef := by
    simpa only [hP.eq] using hR.conjTranspose_mul_mul_same P
  have hdiag (i : ι) : 0 ≤ (P * R * P) i i := by
    simpa using hcost.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hi : ∃ i, 0 < P i i := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos (fun i _ => h i))
  obtain ⟨i, hi⟩ := hi
  by_contra! h
  have hsum : (∑ k, P k k / 32) < ∑ k, (P * R * P) k k := by
    apply Finset.sum_lt_sum _ ⟨i, Finset.mem_univ _, h i hi⟩
    intro k _
    by_cases hk : 0 < P k k
    · exact (h k hk).le
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hk) (by norm_num)).trans (hdiag k)
  rw [← Finset.sum_div] at hsum
  exact hsum.not_ge ((compressed_trace_le hR hP hPP).trans hbudget)

/-- Apply the curvature estimate on the projected axes. Its derivation from
the barrier is a hypothesis here. -/
theorem projected_descent (hR : R.PosSemidef) (hP : P.IsHermitian) (hPP : P * P = P)
    (hpos : 0 < P.trace) (hbudget : R.trace ≤ P.trace / 32)
    (curvature : ι → ℝ)
    (hcurv : ∀ i, curvature i ≤ 2 * (P * R * P) i i - P i i / 12) :
    ∃ i, 0 < P i i ∧ curvature i ≤ -(P i i) / 48 ∧ curvature i < 0 := by
  obtain ⟨i, hi, hc⟩ := projected_column hR hP hPP hpos hbudget
  have hd : curvature i ≤ -(P i i) / 48 := by linarith only [hcurv i, hc]
  exact ⟨i, hi, hd, by linarith only [hd, hi]⟩

end MatrixDiscrepancy
