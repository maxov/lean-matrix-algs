import Algorithms.Laplacian.Concentration.Theory.EnergyCoordinates
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A local trace exponential estimate for a symmetric perturbation.
Comparing the two eigenbases keeps all exponentials scalar. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n : ℕ} {A B X : Mat n}

def axis (h : A.IsHermitian) (i : Fin n) : Vec n := h.eigenvectorBasis i

theorem unit (h : A.IsHermitian) (i : Fin n) :
    axis h i ⬝ᵥ axis h i = 1 := by
  have t := real_inner_self_eq_norm_sq (h.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,h.eigenvectorBasis.orthonormal.1,one_pow] at t
  exact t

theorem parseval (h : A.IsHermitian) (x y : Vec n) :
    ∑ i, (axis h i ⬝ᵥ x) * (axis h i ⬝ᵥ y) = x ⬝ᵥ y := by
  have t := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at t
  simpa only [axis,dotProduct_comm y] using t

theorem move (h : A.IsHermitian) (x y : Vec n) : x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  have sym : Aᵀ = A := by simpa using h.eq
  rw [dotProduct_mulVec,← vecMul_transpose A x,sym]

open scoped Classical in
def phi (A : Mat n) := if h : A.IsHermitian then ∑ i, Real.exp (h.eigenvalues i) else 0

theorem phi_eq (h : A.IsHermitian) : phi A = ∑ i, Real.exp (h.eigenvalues i) := by
  rw [phi,dite_eq_left h]

theorem nonneg (A : Mat n) : 0 ≤ phi A := by
  unfold phi
  split
  · exact sum_nonneg fun _ _ => (Real.exp_pos _).le
  exact le_rfl

private theorem tangent (a b : ℝ) :
    Real.exp b - Real.exp a ≤ Real.exp b * (b-a) := by
  have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [← Real.exp_add,add_sub_cancel] at t
  linarith

private def left (w z t : ℝ) := w^2 + 2*w*t - 3/2*z^2 - 2*t^2
private def right (w z t : ℝ) := w^2 + w*z + 2*w*t + 3/2*z^2 + 2*t^2

private theorem pair (a b w z t : ℝ) (hz : z = (b-a)*w) :
    Real.exp b * left w z t ≤ Real.exp a * right w z t := by
  have aa := Real.exp_pos a
  have bb := Real.exp_pos b
  have u : z*(z+2*t) ≤ 3/2*z^2 + 2*t^2 := by nlinarith [sq_nonneg (z-2*t)]
  have v : 0 ≤ 3/2*z^2 + 2*t^2 := by positivity
  have old : (Real.exp b - Real.exp a) * w^2 ≤ Real.exp b * w*z := by
    rw [hz]
    linarith only [mul_le_mul_of_nonneg_right (tangent a b) (sq_nonneg w)]
  have diff : (Real.exp b - Real.exp a) * (w*(z+2*t)) ≤
      (Real.exp b + Real.exp a) * (3/2*z^2 + 2*t^2) := by
    have eq : (b-a) * (w*(z+2*t)) = z*(z+2*t) := by rw [← mul_assoc,← hz]
    rcases le_total 0 (w*(z+2*t)) with h|h
    · refine (mul_le_mul_of_nonneg_right (tangent a b) h).trans ?_
      rw [mul_assoc,eq]
      exact mul_le_mul_of_nonneg_left u bb.le |>.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right aa.le) v)
    have s := mul_le_mul_of_nonpos_right (tangent b a) h
    have le := (mul_le_mul_of_nonneg_left u aa.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bb.le) v)
    rw [← eq] at le
    linarith only [s,le]
  unfold left right
  linarith only [old,diff]

def Half (X : Mat n) := ∀ x, 4 * ((X *ᵥ x) ⬝ᵥ (X *ᵥ x)) ≤ x ⬝ᵥ x

private theorem rows (h : A.IsHermitian) (sym : X.IsHermitian) (small : Half X)
    (v : Vec n) (hv : v ⬝ᵥ v = 1) :
    (1 ≤ ∑ i, left (axis h i ⬝ᵥ v) (axis h i ⬝ᵥ X *ᵥ v)
      ((X *ᵥ axis h i) ⬝ᵥ X *ᵥ v)) ∧
    (∑ i, right (axis h i ⬝ᵥ v) (axis h i ⬝ᵥ X *ᵥ v)
      ((X *ᵥ axis h i) ⬝ᵥ X *ᵥ v)) ≤ 1 + quad X v + 4 * ((X *ᵥ v) ⬝ᵥ X *ᵥ v) := by
  simp only [left,right,← move sym (axis h _) (X *ᵥ v),sq,mul_assoc,sum_add_distrib,
    sum_sub_distrib,← mul_sum,parseval,hv,quad]
  rw [move sym v (X *ᵥ v)]
  constructor <;> linarith only [small (X *ᵥ v)]

theorem local_bound (h : A.IsHermitian) (sym : X.IsHermitian) (small : Half X) :
    phi (A+X) ≤ ∑ i, Real.exp (h.eigenvalues i) *
      (1 + quad X (axis h i) + 4 * ((X *ᵥ axis h i) ⬝ᵥ X *ᵥ axis h i)) := by
  let g := h.add sym
  rw [phi_eq g]
  let u := axis h
  let v := axis g
  have gap (i j) : u i ⬝ᵥ X *ᵥ v j =
      (g.eigenvalues j - h.eigenvalues i) * (u i ⬝ᵥ v j) := by
    have t : A *ᵥ u i = h.eigenvalues i • u i := h.mulVec_eigenvectorBasis i
    have s : (A+X) *ᵥ v j = g.eigenvalues j • v j := g.mulVec_eigenvectorBasis j
    have eq := congrArg (fun z => u i ⬝ᵥ z) s
    simp only [add_mulVec,dotProduct_add,move h,t,smul_dotProduct,dotProduct_smul,
      smul_eq_mul] at eq
    linarith only [eq]
  refine le_trans (b := ∑ j, ∑ i, Real.exp (g.eigenvalues j) *
    left (u i ⬝ᵥ v j) (u i ⬝ᵥ X *ᵥ v j) ((X *ᵥ u i) ⬝ᵥ X *ᵥ v j)) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    rw [← mul_sum]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (rows h sym small _ (unit g j)).1
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have row := mul_le_mul_of_nonneg_left (rows g sym small _ (unit h i)).2
    (Real.exp_pos (h.eigenvalues i)).le
  rw [mul_sum] at row
  refine le_trans (sum_le_sum fun j _ => ?_) row
  change _ ≤ _ * right (v j ⬝ᵥ u i) (v j ⬝ᵥ X *ᵥ u i) ((X *ᵥ v j) ⬝ᵥ X *ᵥ u i)
  rw [dotProduct_comm (v j) (u i),dotProduct_comm (v j) (X *ᵥ u i),← move sym (u i) (v j),
    dotProduct_comm (X *ᵥ v j)]
  exact pair _ _ _ _ _ (gap i j)

end
end GraphAlgorithms.Elim.MGF
