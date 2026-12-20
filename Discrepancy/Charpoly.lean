import MatrixAlgorithms.SolvePair
import Discrepancy.Scale
import Discrepancy.Exact
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Characteristic polynomials and exact semidefinite comparisons

Evaluate det(tI − A) at the integers from 0 to n, inclusive. The resulting
Vandermonde system is nonsingular even if A has repeated or zero eigenvalues.
The rational inverse from MatrixAlgorithms.Elimination serves both the real and imaginary
parts of the samples. The sampling bound counts scalar operations, and
the interpolation bounds charge one inversion and either one or two queries.
-/

namespace MatrixDiscrepancy.Gaussian
open Matrix
open scoped ComplexOrder MatrixOrder
variable {n : ℕ}

noncomputable section

def charShift (A : Mat n) (i : Fin (n+1)) : Mat n :=
  scalar (Fin n) (i.val : ℂ) - A

def charV (n : ℕ) : Mat (n+1) := vandermonde fun i => (i.val : ℂ)

def charSamples (A : Mat n) (i : Fin (n+1)) := detRun (charShift A i)

theorem samples_ops (A : Mat n) : (∑ i, (charSamples A i).2) ≤ (n+1)*(3*n^3) := by
  have hs : (∑ i, (charSamples A i).2) ≤ ∑ _ : Fin (n+1), 3*n^3 :=
    Finset.sum_le_sum fun i _ => (detRun_correct (charShift A i)).2
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hs

theorem char_interpolate (A : Mat n) :
    (fun i => (charSamples A i).1) =
      charV n *ᵥ (fun j : Fin (n+1) => A.charpoly.coeff j.val) := by
  funext i
  rw [charSamples, (detRun_correct _).1, charShift, ← Matrix.eval_charpoly,
    Polynomial.eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    ← Fin.sum_univ_eq_sum_range, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [charV, vandermonde_apply, mul_comm]

end

namespace Exact

def scalarR (n : ℕ) (q : ℚ) : Table n :=
  Matrix.of fun i j => if i = j then (q, 0) else (0, 0)

def gridMatrix (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  vandermonde fun i => (i.val : ℚ)

theorem gridMatrix_unit (n : ℕ) : IsUnit (gridMatrix n).det := by
  apply isUnit_iff_ne_zero.mpr
  apply det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℚ) h)

def samples (A : Table n) : Vector G (n+1) :=
  Vector.ofFn fun i => evaluate (materialize (scalarR n (i.val : ℚ) - A))

open MatrixAlgorithms.Elimination in
/-- All coefficients in ascending order, using the same inverse for both components. -/
def coeffRun (A : Table n) : Vector G (n+1) :=
  let y := samples A
  let W := storeMatrix (gaussJordan (readMatrix (storeMatrix (gridMatrix n))))
  Vector.ofFn fun j =>
    ((readMatrix W *ᵥ fun i => (y[i]).1) j, (readMatrix W *ᵥ fun i => (y[i]).2) j)

open MatrixAlgorithms MatrixAlgorithms.Elimination Cslib.GenericRAM in
/-- Interpolate either component once the grid and that sample vector are in memory. -/
theorem interpolate_spec (n : ℕ) (y : Fin (n+1) → ℚ) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 8 (n+1) ≤ w) :
    let f := Rat.castHom ℝ
    ExecutesSlice (M := Algebraic.real) w (solveProgram.program 16)
      (.initList (.inl 0) (rhsEnc.encode ⟨⟨n+1,(gridMatrix n).map f⟩,f ∘ y⟩))
      (vectorEnc.encode (List.ofFn (f ∘ (gaussJordan (gridMatrix n) *ᵥ y))))
      (solveTime (n+1)+10) :=
  solve_cast _ _ (gridMatrix_unit n) y hw

open MatrixAlgorithms MatrixAlgorithms.Elimination Cslib.GenericRAM in
/-- Starting with the grid and the two sample components, return both components
of every coefficient. The second solve reuses the first inverse. -/
theorem coefficients_spec (A : Table n) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (n+1) ≤ w) :
    let f := Rat.castHom ℝ
    let a : Two := ⟨⟨⟨n+1,(gridMatrix n).map f⟩,fun i => f (samples A)[i].1⟩,
      fun i => f (samples A)[i].2⟩
    ExecutesSlice (M := Algebraic.real) w (pairProgram.program 23)
      (.initList (.inl 0) (twoEnc.encode a))
      (resultEnc.encode (List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].1,
        List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].2)) (pairTime (n+1)+1) := by
  intro f a
  have eq : solutions a =
      (List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].1,
       List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].2) := by
    simp [coeffRun,read_store,-List.ofFn_succ]
    exact Prod.ext
      (congrArg List.ofFn (solve_map _ f (gridMatrix_unit n) (fun i => (samples A)[i].1)).symm)
      (congrArg List.ofFn (solve_map _ f (gridMatrix_unit n) (fun i => (samples A)[i].2)).symm)
  rw [← eq]
  exact pair_run (a := a) hw

theorem scalarR_eq (n : ℕ) (q : ℚ) :
    (scalarR n q).map embed = scalar (Fin n) (q : ℂ) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [scalarR, scalar_apply, h, embed, Complex.ext_iff]

theorem gridMatrix_eq (n : ℕ) : (gridMatrix n).map (Rat.castHom ℂ) = charV n := by
  ext i j
  simp [gridMatrix, charV, vandermonde_apply]

theorem samples_eq (A : Table n) (i : Fin (n+1)) :
    embed ((samples A)[i.val]) = (charSamples (A.map embed) i).1 := by
  have ht : (scalarR n (i.val : ℚ) - A).map embed = charShift (A.map embed) i := by
    rw [charShift, ← Rat.cast_natCast (α := ℂ), ← scalarR_eq]
    refine Matrix.ext fun j k => ?_
    simp only [map_apply, Matrix.sub_apply, embed_sub]
  simp [samples, materialize_eq, evaluate_eq, ht, charSamples]

theorem coeffRun_correct (A : Table n) (j : Fin (n+1)) :
    embed ((coeffRun A)[j]) = (A.map embed).charpoly.coeff j.val := by
  let W := MatrixAlgorithms.Elimination.gaussJordan (gridMatrix n)
  have hw : W.map (Rat.castHom ℂ) * charV n = 1 := by
    rw [← gridMatrix_eq]
    exact MatrixAlgorithms.Elimination.gaussJordan_map_mul _ _ (gridMatrix_unit n)
  have hy : (fun i : Fin (n+1) => embed (samples A)[i]) =
      charV n *ᵥ (fun k : Fin (n+1) => (A.map embed).charpoly.coeff k.val) :=
    (funext (samples_eq A)).trans (char_interpolate _)
  suffices embed ((coeffRun A)[j]) =
      (W.map (Rat.castHom ℂ) *ᵥ fun i => embed (samples A)[i]) j by
    rw [this, hy, mulVec_mulVec, hw, one_mulVec]
  simp only [coeffRun, MatrixAlgorithms.Elimination.read_store]
  apply Complex.ext <;>
    simp [W, embed, mulVec, dotProduct, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im]

/-- The sign check uses rational comparisons, including the check that
the imaginary part vanishes. -/
def nonnegative (z : G) : Bool := decide (0 ≤ z.1 ∧ z.2 = 0)

theorem nonnegative_iff (z : G) : nonnegative z = true ↔ 0 ≤ embed z := by
  rw [nonnegative, decide_eq_true_eq, Complex.nonneg_iff]
  simp [embed, eq_comm (a := (0:ℝ))]

def psd (A : Table n) : Bool :=
  let c := coeffRun (-A)
  (List.finRange (n+1)).all fun j => nonnegative c[j]

theorem psd_correct {A : Table n} (h : (A.map embed).IsHermitian) :
    psd A = true ↔ 0 ≤ A.map embed := by
  have hn : (-A).map embed = -(A.map embed) := by
    refine Matrix.ext fun i j => ?_
    simp [embed, Complex.ext_iff]
  have hs := Scale.charpoly_test h.neg
  rw [neg_neg, Fintype.card_fin] at hs
  simp only [psd, List.all_eq_true, List.mem_finRange, forall_true_left, nonnegative_iff,
    coeffRun_correct, hn, hs]
  exact ⟨fun ht k hk => ht ⟨k, Nat.lt_succ_of_le hk⟩, fun ht j => ht _ (Nat.le_of_lt_succ j.isLt)⟩

def scaleTest (S : Table n) (q : ℚ) := psd (scalarR n (q^2) - S)

theorem comparison_eq (S : Table n) (q : ℚ) : (scalarR n (q^2) - S).map embed =
    (q : ℝ)^2 • (1 : Mat n) - S.map embed := by
  refine Matrix.ext fun i j => ?_
  rw [map_apply, Matrix.sub_apply, embed_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j <;>
    simp [scalarR, hij, embed, Complex.ext_iff, -Complex.ofReal_pow, -Complex.ofReal_ratCast]

theorem comparison_hermitian {S : Table n} (h : (S.map embed).IsHermitian) (q : ℚ) :
    ((scalarR n (q^2) - S).map embed).IsHermitian := by
  rw [comparison_eq]
  apply IsHermitian.sub _ h
  rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]

theorem scaleTest_exact {S : Table n} (h : (S.map embed).IsHermitian) :
    Scale.Exact (S.map embed) (scaleTest S) := by
  intro q _
  rw [scaleTest, psd_correct (comparison_hermitian h q), comparison_eq, sub_nonneg]

/-! ## From input rationals to the entire dyadic scale search -/

open scoped Matrix.Norms.L2Operator

def realTrace (S : Table n) : ℚ := ∑ i, (S i i).1

theorem realTrace_eq (S : Table n) : (S.map embed).trace.re = (realTrace S : ℝ) := by
  simp [realTrace, Matrix.trace, Complex.re_sum, embed]

def searchHeight (S : Table n) := Scale.height n (realTrace S)

def search (S : Table n) : ℚ := Scale.scale (scaleTest S) (searchHeight S)

theorem search_correct {S : Table n} (hs : 0 ≤ S.map embed) (hn : S.map embed ≠ 0) :
    0 < (search S : ℝ) ∧ 99 / 100 * Real.sqrt ‖S.map embed‖ ≤ (search S : ℝ) ∧
      (search S : ℝ) ≤ Real.sqrt ‖S.map embed‖ := by
  have ht := Scale.bracket hs (norm_pos_iff.mpr hn) (realTrace_eq S)
  rw [Fintype.card_fin] at ht
  have he := scaleTest_exact (Matrix.nonneg_iff_posSemidef.mp hs).isHermitian
  exact Scale.scale_spec _ _ _ (Scale.test_iff hs he) ht.1 ht.2

def logQueries (S : Table n) : List ℕ :=
  Scale.queries (scaleTest S) (searchHeight S) (Scale.calls (searchHeight S)) 0

theorem logQueries_length (S : Table n) :
    (logQueries S).length = Scale.calls (searchHeight S) :=
  Scale.queries_length _ _ _ _

/-- Recover input pairs once, then compute all comparisons on that table. -/
theorem table_exists {M : Mat n} (hr : M ∈ Binomial.gaussianRat.matrix) :
    ∃ T : Table n, T.map embed = M := by
  choose x y hx hy using fun i j => show ∃ a b : ℚ,
    (M i j).re = (a : ℝ) ∧ (M i j).im = (b : ℝ) from hr i j
  exact ⟨Matrix.of fun i j => (x i j, y i j),
    Matrix.ext fun i j => Complex.ext (hx i j).symm (hy i j).symm⟩

noncomputable def scaleFor {M : Mat n} (hr : M ∈ Binomial.gaussianRat.matrix) : ℚ :=
  if M = 0 then 1 else search (table_exists hr).choose

theorem scaleFor_spec {M : Mat n} (hr : M ∈ Binomial.gaussianRat.matrix) (hs : 0 ≤ M) :
    0 < (scaleFor hr : ℝ) ∧ 99 / 100 * Real.sqrt ‖M‖ ≤ (scaleFor hr : ℝ) ∧
      (M ≠ 0 → (scaleFor hr : ℝ) ≤ Real.sqrt ‖M‖) := by
  unfold scaleFor
  split
  · rename_i h
    simp [h]
  · rename_i h
    have ht := (table_exists hr).choose_spec
    have result := search_correct (S := (table_exists hr).choose) (ht.symm ▸ hs) (ht.symm ▸ h)
    rw [ht] at result
    exact ⟨result.1, result.2.1, fun _ => result.2.2⟩

end Exact
end MatrixDiscrepancy.Gaussian

namespace MatrixDiscrepancy.Scale
open Matrix Binomial Normalization
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Two-sided signing with the exact Gaussian-rational scale search. -/
theorem rational_grid_signing (n d r : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hRat : ∀ i, A i ∈ gaussianRat.matrix)
    (hr : ∀ i, (A i).rank ≤ r) (z : Fin n → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    let p := max 2 (Nat.clog 2 (2*r))
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖∑ i, (s i - z i) • A i‖ ≤ 32 * Real.sqrt p * Real.sqrt ‖∑ i, A i ^ 2‖ := by
  intro p
  let S := (p:ℝ) • (∑ i, A i ^ 2)
  have hp : 2 ≤ p := le_max_left _ _
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpow : 2 * r ≤ 2 ^ p :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_right _ _)
  have hS : 0 ≤ S := smul_nonneg hp'.le (by simpa only [pow_two] using sum_square_nonneg A hA)
  have normS : ‖S‖ = (p:ℝ) * ‖∑ i, A i ^ 2‖ := by
    unfold S
    rw [norm_smul, Real.norm_of_nonneg hp'.le]
  rcases (norm_nonneg (∑ i, A i ^ 2)).eq_or_lt with hz0|hs
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    simp [zero_variance A hA hz0.symm]
  have hpos : 0 < ‖S‖ := normS.symm ▸ mul_pos hp' hs
  obtain ⟨hL,hacc,htop⟩ := Gaussian.Exact.scaleFor_spec (variance_rational hRat p) hS
  specialize htop (norm_pos_iff.mp hpos)
  obtain ⟨-, -, -, s, hs', hfinal⟩ := grid_reduction A hA hRat p hp
    (fun i => (Nat.mul_le_mul_left 2 (hr i)).trans hpow) z hz _ hL hacc
  refine ⟨s, hs', hfinal.trans ?_⟩
  rw [normS, Real.sqrt_mul hp'.le] at htop
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left htop (by norm_num)

end MatrixDiscrepancy.Scale
