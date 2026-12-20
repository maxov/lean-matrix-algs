import MatrixAlgorithms.Banked.Dense
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Gauss–Jordan on [Aᵀ A | Aᵀ]. Store only the right block X.
The left block is X A, so each step needs just one new matrix-vector
product, a rank-one update and a copy. The RAM proof uses ℝ.
The executable rational projector uses the same invariant over ℚ. -/
namespace RealRAM.Dense
open Matrix

variable {K : Type*} [Field K] {n : ℕ} {A X : Matrix (Fin n) (Fin n) K}

/-- Already reduced columns are identity columns. The change from Aᵀ
annihilates vectors orthogonal to all those columns of A. -/
structure Reduced (A X : Matrix (Fin n) (Fin n) K) (k : ℕ) : Prop where
  done : ∀ j : Fin n, j.val < k → ∀ i, dotProduct (X i) (Aᵀ j) = (1 : Matrix (Fin n) (Fin n) K) i j
  span : ∀ u : Fin n → K, (∀ j : Fin n, j.val < k → dotProduct u (Aᵀ j) = 0) →
    ∀ i, dotProduct (X i) u = dotProduct (Aᵀ i) u

theorem start (A : Matrix (Fin n) (Fin n) K) : Reduced A Aᵀ 0 :=
  ⟨fun _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ _ _ => rfl⟩

def column (A X : Matrix (Fin n) (Fin n) K) (k : Fin n) : Fin n → K := X *ᵥ (Aᵀ k)

/-- The pivot equals the squared norm of the pivot row. If it vanished,
the corresponding row of A⁻¹ would pair with that row to give both 0 and 1. -/
theorem pivot [LinearOrder K] [IsStrictOrderedRing K] (inv : IsUnit A.det)
    (k : Fin n) (h : Reduced A X k.val) :
    column A X k k ≠ 0 := by
  intro hz
  change dotProduct (X k) (Aᵀ k) = 0 at hz
  have hk : X k = 0 := by
    apply dotProduct_self_eq_zero.mp
    have orth (j : Fin n) (hj : j.val < k.val) : dotProduct (X k) (Aᵀ j) = 0 := by
      rw [h.done j hj k, Matrix.one_apply, ite_eq_right (show k ≠ j by intro e; subst j; omega)]
    rw [h.span _ orth k, dotProduct_comm, hz]
  have dual (j : Fin n) : dotProduct (A⁻¹ k) (Aᵀ j) = (1 : Matrix (Fin n) (Fin n) K) k j := by
    change (A⁻¹ * A) k j = _
    rw [Matrix.nonsing_inv_mul A inv]
  have orth (j : Fin n) (hj : j.val < k.val) : dotProduct (A⁻¹ k) (Aᵀ j) = 0 := by
    rw [dual j, Matrix.one_apply, ite_eq_right (show k ≠ j by intro e; subst j; omega)]
  have eq := h.span _ orth k
  rw [hk, zero_dotProduct, dotProduct_comm, dual k, Matrix.one_apply_eq] at eq
  exact zero_ne_one eq

def factor (v : Fin n → K) (k i : Fin n) : K :=
  ((1 : Matrix (Fin n) (Fin n) K) i k - v i) / v k

def eliminate (X : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (k : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i => X i + factor v k i • X k

theorem eliminate_dot (X : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (k i : Fin n) (u : Fin n → K) :
    dotProduct (eliminate X v k i) u =
      dotProduct (X i) u + factor v k i * dotProduct (X k) u := by
  change dotProduct (X i + factor v k i • X k) u = _
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem reduce_step_of_ne_zero (k : Fin n) (h : Reduced A X k.val)
    (hp : column A X k k ≠ 0) :
    Reduced A (eliminate X (column A X k) k) (k.val+1) := by
  constructor
  · intro j hj i
    rw [eliminate_dot]
    by_cases he : j = k
    · subst j
      change column A X k i + factor (column A X k) k i * column A X k k = _
      rw [factor, div_mul_cancel₀ _ hp]
      ring
    have lt : j.val < k.val := by omega
    rw [h.done j lt i, h.done j lt k, Matrix.one_apply_ne (Ne.symm he), mul_zero, add_zero]
  · intro u hu i
    rw [eliminate_dot, h.span u (fun j hj => hu j (by omega)) i,
      h.span u (fun j hj => hu j (by omega)) k, dotProduct_comm (Aᵀ k), hu k (by omega),
      mul_zero, add_zero]

theorem reduce_step [LinearOrder K] [IsStrictOrderedRing K] (inv : IsUnit A.det)
    (k : Fin n) (h : Reduced A X k.val) :
    Reduced A (eliminate X (column A X k) k) (k.val+1) :=
  reduce_step_of_ne_zero k h (pivot inv k h)

/-- Completing all columns already certifies a left inverse. -/
theorem Reduced.leftInverse (h : Reduced A X n) : X * A = 1 :=
  Matrix.ext fun i j => h.done j j.isLt i

theorem Reduced.isUnit (h : Reduced A X n) : IsUnit A.det :=
  Matrix.isUnit_det_of_left_inverse h.leftInverse

theorem finish (inv : IsUnit A.det) (h : Reduced A X n) : X = A⁻¹ := by
  rw [← Matrix.mul_nonsing_inv_cancel_right A X inv, h.leftInverse, one_mul]

end RealRAM.Dense
