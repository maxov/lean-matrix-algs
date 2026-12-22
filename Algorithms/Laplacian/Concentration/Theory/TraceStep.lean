import Algorithms.Laplacian.Concentration.Theory.TraceExponential

/-! Spectral conversion rules for the local exponential bound. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n : ℕ} {A : Mat n}

theorem sym_smul (h : A.IsHermitian) (t : ℝ) : (t • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul,star_trivial,h.eq]

theorem quad_smul (t : ℝ) (M : Mat n) (v : Vec n) :
    quad (t • M) v = t * quad M v := by simp [quad,smul_mulVec,dotProduct_smul]

theorem quad_sub (M N : Mat n) (v : Vec n) :
    quad (M-N) v = quad M v - quad N v := by
  rw [quad,sub_mulVec,dotProduct_sub]; rfl

theorem eig (h : A.IsHermitian) (i : Fin n) (v : Vec n) :
    axis h i ⬝ᵥ A *ᵥ v = h.eigenvalues i * (axis h i ⬝ᵥ v) := by
  have ev : A *ᵥ axis h i = h.eigenvalues i • axis h i := h.mulVec_eigenvectorBasis i
  rw [move h,ev,smul_dotProduct,smul_eq_mul]

theorem rayleigh (h : A.IsHermitian) (i : Fin n) :
    quad A (axis h i) = h.eigenvalues i := by rw [quad,eig h,unit,mul_one]

theorem upper (h : A.IsHermitian) {a : ℝ} (le : ∀ i, h.eigenvalues i ≤ a) (v : Vec n) :
    quad A v ≤ a * (v ⬝ᵥ v) := by
  rw [quad,← parseval h v (A *ᵥ v),← parseval h v v,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [eig h,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (le i) (mul_self_nonneg _)

theorem half_of_quad (h : A.IsHermitian) (le : ∀ v, |quad A v| ≤ (v ⬝ᵥ v)/2) :
    Half A := by
  intro v
  rw [← parseval h (A *ᵥ v) (A *ᵥ v),← parseval h v v,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e := le (axis h i)
  rw [rayleigh h,unit] at e
  have b := (sq_le_sq.mpr (e.trans (le_abs_self _)))
  rw [eig h]
  nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (axis h i ⬝ᵥ v))]

/-- Positive matrices with spectrum at most c satisfy A² ≤ cA. -/
theorem square_le (h : A.IsHermitian) {c : ℝ}
    (le : ∀ v, 0 ≤ quad A v ∧ quad A v ≤ c * (v ⬝ᵥ v)) (v : Vec n) :
    (A *ᵥ v) ⬝ᵥ A *ᵥ v ≤ c * quad A v := by
  rw [quad,← parseval h (A *ᵥ v) (A *ᵥ v),← parseval h v (A *ᵥ v),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have b := le (axis h i)
  rw [rayleigh h,unit,mul_one] at b
  rw [eig h]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b.2 b.1)
    (sq_nonneg (axis h i ⬝ᵥ v))]

theorem phi_zero (n : ℕ) : phi (0 : Mat n) = n := by
  have h : (0 : Mat n).IsHermitian := isHermitian_zero
  have ev (i) : h.eigenvalues i = 0 := by rw [← rayleigh h]; simp [quad]
  simp [phi_eq h,ev]

theorem detects (h : A.IsHermitian) {a : ℝ} (v : Vec n)
    (bad : a * (v ⬝ᵥ v) < quad A v) : Real.exp a ≤ phi A := by
  by_contra! lt
  apply (not_le_of_gt bad)
  apply upper h
  intro i
  apply Real.exp_le_exp.mp
  refine le_trans ?_ lt.le
  rw [phi_eq h]
  exact single_le_sum (f := fun j => Real.exp (h.eigenvalues j))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ i)

end
end GraphAlgorithms.Elim.MGF
