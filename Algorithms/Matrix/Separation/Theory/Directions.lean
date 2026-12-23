import Algorithms.Matrix.Separation.Theory.Oracle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat

/-! Maintain the rational witness map throughout the sweep, including at
zero pivots. The lower right block needs no mathematical invariant. -/
namespace MatrixAlgorithms.PSD
open Matrix MatrixAlgorithms.Rational
variable {n : ℕ} {i j : Fin n} {Q : Table n} {A : Matrix (Fin n) (Fin n) ℚ}

def Lift (A : Matrix (Fin n) (Fin n) ℚ) (Q : Table n) : Prop :=
  ∀ i j, direction Q i ⬝ᵥ A.mulVec (direction Q j) = top Q i j

theorem lift_augment (A : Matrix (Fin n) (Fin n) ℚ) : Lift A (augment A) := by
  have eq (i : Fin n) : direction (augment A) i = Pi.single i 1 := by
    funext r
    simp [direction,augment,Pi.single_apply]
  intro i j
  rw [eq,eq,single_dotProduct,one_mul,mulVec_single_one]
  rfl

private theorem direction_update (p i : Fin n) :
    direction (residual Q (.inl p)) i =
      direction Q i - (top Q i p / top Q p p) • direction Q p := by
  funext r
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,direction,residual,top,div_eq_mul_inv]
  ring

theorem Lift.step (lift : Lift A Q) (sym : ∀ a b, Q a b = Q b a) (p : Fin n) :
    Lift A (residual Q (.inl p)) := by
  by_cases zero : top Q p p = 0
  · rw [residual_zero (Q := Q) (p := .inl p) zero]
    exact lift
  intro i j
  unfold Lift at lift
  have eq : top Q p j = top Q j p := sym _ _
  change _ = top Q i j - top Q i p * top Q j p / top Q p p
  rw [direction_update,direction_update,mulVec_sub,mulVec_smul]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,smul_eq_mul,lift,eq]
  field_simp
  ring

private theorem indefinite (lift : Lift A Q) (sym : ∀ a b, Q a b = Q b a)
    (zero : top Q i i = 0) (bad : top Q j i ≠ 0) :
    witness Q i j ⬝ᵥ A.mulVec (witness Q i j) < 0 := by
  have ne : i ≠ j := by rintro rfl; contradiction
  have eq : top Q i j = top Q j i := sym _ _
  have w : witness Q i j =
      (2 * top Q j i) • direction Q j - (top Q j j + 1) • direction Q i := ite_eq_right ne
  unfold Lift at lift
  have val : witness Q i j ⬝ᵥ A.mulVec (witness Q i j) = -(2 * top Q j i)^2 := by
    rw [w,mulVec_sub,mulVec_smul,mulVec_smul]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      lift,eq,zero]
    ring
  rw [val]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero (by decide) bad))

theorem Lift.negative (lift : Lift A Q) (sym : ∀ a b, Q a b = Q b a)
    (bad : detect Q i = some j) : witness Q i j ⬝ᵥ A.mulVec (witness Q i j) < 0 := by
  unfold detect at bad
  split at bad
  · next neg =>
    obtain rfl := Option.some.inj bad
    simpa [witness,lift i i] using neg
  split at bad
  · next zero =>
    have nz := List.find?_some bad
    exact indefinite lift sym zero (by simpa using nz)
  contradiction

end MatrixAlgorithms.PSD
