import Algorithms.Matrix.Separation.Theory.Oracle
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-! Every accepted pivot removes a positive semidefinite rank-one term.
A zero pivot can only be accepted if its entire active column vanishes. -/
namespace MatrixAlgorithms.PSD
open Matrix MatrixAlgorithms.Rational
variable {n : ℕ} {i j : Fin n} {Q : Table n}

/-- Casting the top principal block to reals is only needed for analysis. -/
noncomputable def realTop (Q : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (top Q i j : ℝ)

theorem augment_symm {A : Matrix (Fin n) (Fin n) ℚ} (sym : Aᵀ = A)
    (a b : Index n) : augment A a b = augment A b a := by
  rcases a with i|i <;> rcases b with j|j
  · exact congrArg (fun B : Matrix (Fin n) (Fin n) ℚ => B j i) sym
  · simp [augment,eq_comm]
  · simp [augment,eq_comm]
  · rfl

theorem detect_none (h : detect Q i = none) :
    0 ≤ top Q i i ∧ (top Q i i = 0 → ∀ j, top Q j i = 0) := by
  by_cases neg : top Q i i < 0
  · simp [detect,neg] at h
  refine ⟨not_lt.mp neg,fun zero => ?_⟩
  simpa [detect,neg,zero,List.find?_eq_none] using h

private theorem recover (h : 0 ≤ top Q i i)
    (p : (realTop (residual Q (.inl i))).PosSemidef) : (realTop Q).PosSemidef := by
  let v (j : Fin n) : ℝ := top Q j i
  have hv : (vecMulVec v v).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
  have nn : 0 ≤ (top Q i i : ℝ)⁻¹ := inv_nonneg.mpr (Rat.cast_nonneg.mpr h)
  have eq : realTop Q = realTop (residual Q (.inl i)) + (top Q i i : ℝ)⁻¹ • vecMulVec v v := by
    ext r s
    simp only [realTop,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      Matrix.of_apply,v,top,Rational.residual,Rat.cast_sub,Rat.cast_mul,Rat.cast_inv,div_eq_mul_inv]
    ring
  rw [eq]
  exact p.add (hv.smul nn)

private theorem cleared (sym : ∀ a b, Q a b = Q b a) (h : detect Q i = none) (j : Fin n) :
    top (residual Q (.inl i)) i j = 0 := by
  change top Q i j - top Q i i * top Q j i / top Q i i = 0
  have eq : top Q i j = top Q j i := sym _ _
  rw [eq]
  by_cases d : top Q i i = 0
  · simp [(detect_none h).2 d j]
  rw [mul_div_cancel_left₀ _ d,sub_self]


private theorem sweep_pos {rows : List (Fin n)} (sym : ∀ a b, Q a b = Q b a)
    (past : ∀ i, i ∉ rows → ∀ j, top Q i j = 0) (h : sweep rows Q = none) :
    (realTop Q).PosSemidef := by
  induction rows generalizing Q with
  | nil =>
    have eq : realTop Q = 0 := by
      ext i j
      simp [realTop,past i (by simp) j]
    rw [eq]
    exact .zero
  | cons i rows ih =>
    cases e : detect Q i with
    | some j => simp [sweep,e] at h
    | none =>
      apply recover (detect_none e).1
      apply ih (residual_symm sym _)
      · intro u hu j
        by_cases hi : u = i
        · subst u
          exact cleared sym e j
        have zero := past u (by simp [hi,hu])
        change top Q u j - top Q u i * top Q j i / top Q i i = 0
        simp [zero]
      simpa [sweep,e,freeze_eq] using h

theorem separate_pos {A : Matrix (Fin n) (Fin n) ℚ} (sym : Aᵀ = A) (h : separate A = none) :
    (A.map (fun q => (q : ℝ))).PosSemidef :=
  sweep_pos (rows := List.finRange n) (augment_symm sym) (fun i hi => (hi (by simp)).elim) h

end MatrixAlgorithms.PSD
