import Algorithms.Matrix.Rational.Theory.Equations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Extending exact rational elimination to real witnesses

To test an identity on real entries, apply arbitrary rational-linear
functionals coordinatewise. Every resulting kernel equation is rational
and admits the same free coordinate reconstruction. Functionals are used
only in the proof, so no real-number computation enters the algorithm.
-/
namespace MatrixAlgorithms.Rational.Equations
open Matrix

variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

private theorem dual_mulVec (f : Module.Dual ℚ ℝ) (x : Fin d → ℝ) :
    f ∘ (A.map (Rat.castHom ℝ) *ᵥ x) = A *ᵥ (f ∘ x) := by
  ext i
  simp only [Function.comp_apply,mulVec,dotProduct,map_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact f.map_smul (A i j) (x j)

private theorem cast_mulVec (x : Fin d → ℚ) :
    A.map (Rat.castHom ℝ) *ᵥ (fun i => (x i : ℝ)) = (fun i => ((A *ᵥ x) i : ℝ)) := by
  ext
  simp [mulVec,dotProduct]

theorem consistent_iff_real : consistent A b = true ↔
    ∃ x, A.map (Rat.castHom ℝ) *ᵥ x = (fun i => (b i : ℝ)) := by
  rw [consistent_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨fun i => (x i : ℝ),by rw [cast_mulVec,hx]⟩
  · rintro ⟨x,hx⟩
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
    refine ⟨f ∘ x, ?_⟩
    rw [← dual_mulVec,hx]
    ext i
    simpa [hf] using f.map_smul (b i) 1

theorem homogeneous_real (y : Fin (k A) → ℝ) :
    A.map (Rat.castHom ℝ) *ᵥ ((N A).map (Rat.castHom ℝ) *ᵥ y) = 0 := by
  ext i
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  change (f ∘ (A.map (Rat.castHom ℝ) *ᵥ ((N A).map (Rat.castHom ℝ) *ᵥ y))) i = 0
  rw [dual_mulVec,dual_mulVec,homogeneous]
  rfl

theorem mulVec_project_real {x : Fin d → ℝ} (h : A.map (Rat.castHom ℝ) *ᵥ x = 0) :
    (N A).map (Rat.castHom ℝ) *ᵥ project A x = x := by
  ext i
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  have hx : A *ᵥ (f ∘ x) = 0 := by rw [← dual_mulVec,h]; ext; simp
  rw [map_sub,sub_eq_zero]
  exact congrFun ((dual_mulVec (N A) f (project A x)).trans (mulVec_project A hx)) i


noncomputable def liftReal (y : Fin (k A) → ℝ) : Fin d → ℝ :=
  (fun i => (offset A b i : ℝ)) + (N A).map (Rat.castHom ℝ) *ᵥ y

theorem liftReal_cast (y : Fin (k A) → ℚ) :
    liftReal A b (fun i => (y i : ℝ)) = (fun i => (lift A b y i : ℝ)) := by
  rw [liftReal,cast_mulVec]
  ext
  simp [lift]

theorem liftReal_spec (hc : consistent A b = true) (y : Fin (k A) → ℝ) :
    A.map (Rat.castHom ℝ) *ᵥ liftReal A b y = (fun i => (b i : ℝ)) := by
  rw [liftReal,mulVec_add,cast_mulVec,offset_spec A b hc,homogeneous_real,add_zero]

theorem project_liftReal (y : Fin (k A) → ℝ) : project A (liftReal A b y) = y := by
  ext i
  have h : offset A b (column A i) = 0 := congrFun (project_offset A b) i
  simp [project,liftReal,h,mulVec,dotProduct,N_column,apply_ite Rat.cast]

theorem liftReal_project {x : Fin d → ℝ}
    (h : A.map (Rat.castHom ℝ) *ᵥ x = (fun i => (b i : ℝ))) :
    liftReal A b (project A x) = x := by
  have hc := (consistent_iff_real A b).mpr ⟨x,h⟩
  let v := fun i => (offset A b i : ℝ)
  have hx := mulVec_project_real A (x := x - v) (by
    unfold v
    rw [mulVec_sub,h,cast_mulVec,offset_spec A b hc,sub_self])
  have hp : project A (x - v) = project A x := by
    ext i
    have hi : offset A b (column A i) = 0 := congrFun (project_offset A b) i
    simp [project,v,hi]
  rw [hp] at hx
  rw [liftReal,hx]
  exact add_sub_cancel v x

/-- The original radius also bounds free parameters. Additional
inequalities on the lifted vector can enforce the converse restriction. -/
theorem project_bounded {x : Fin d → ℝ} {R : ℝ} (hx : ∀ i, |x i| ≤ R) :
    ∀ i, |project A x i| ≤ R := fun i => hx (column A i)

end MatrixAlgorithms.Rational.Equations
