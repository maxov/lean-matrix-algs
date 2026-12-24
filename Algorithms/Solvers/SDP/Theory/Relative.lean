import Algorithms.Solvers.SDP.Theory.Equations
import Algorithms.Solvers.SDP.Theory.Maximize
import Algorithms.Matrix.Rational.Theory.EquationBounds

/-!
# Additive optimization in the prescribed affine space

The inner ball is relative to the input equations. Neither strict
positive definiteness of each pencil nor full row rank of the equations
is required. The algorithm computes the radius distortion of its rational
parametrization and returns a feasible point in the original coordinates.
-/
namespace MatrixAlgorithms.SDP.Equations
open Matrix Ellipsoid MatrixAlgorithms.Rational.Equations

variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (L : System d)

def Feasible (x : Fin d → ℝ) :=
  A.map (Rat.castHom ℝ) *ᵥ x = embed b ∧ System.Feasible L x

def RelativeInner (ρ : ℝ) (z : Fin d → ℝ) :=
  A.map (Rat.castHom ℝ) *ᵥ z = embed b ∧ ∀ x,
    A.map (Rat.castHom ℝ) *ᵥ x = embed b → (x-z) ⬝ᵥ (x-z) ≤ ρ^2 → System.Feasible L x

def maximize (c : Fin d → ℚ) (B ρ ε : ℚ) : Option (Fin d → ℚ) :=
  if consistent A b then
    ((system A b L).maximize (c ᵥ* N A) B (ρ / stretch A) ε).map (lift A b)
  else none

variable {A b L} {B ρ ε : ℚ} {c : Fin d → ℚ}

theorem maximize_sound {x : Fin d → ℚ} (h : maximize A b L c B ρ ε = some x) :
    A *ᵥ x = b ∧ System.Feasible L (embed x) := by
  unfold maximize at h
  split at h
  next hc =>
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    have hL := (system_feasible A b L _).mp (System.maximize_sound hy)
    unfold embed at hL
    rw [liftReal_cast] at hL
    exact ⟨lift_spec A b hc y,hL⟩
  next => contradiction

theorem project_feasible {x : Fin d → ℝ} (h : Feasible A b L x) :
    System.Feasible (system A b L) (project A x) := by
  rw [system_feasible,liftReal_project A b h.1]
  exact h.2

theorem reduced_outer (hc : consistent A b = true) {R : ℝ}
    (ho : OuterBound (Feasible A b L) R) : OuterBound (System.Feasible (system A b L)) R := by
  intro y hy
  have h := ho (liftReal A b y) ⟨liftReal_spec A b hc _,(system_feasible A b L _).mp hy⟩
  have le := project_sq_le A (liftReal A b y)
  rw [project_liftReal] at le
  exact le.trans h

theorem reduced_inner {z : Fin d → ℝ} (hi : RelativeInner A b L ρ z) :
    Inner (System.Feasible (system A b L)) (↑(ρ / stretch A) : ℝ) (project A z) := by
  have hc := (consistent_iff_real A b).mpr ⟨z,hi.1⟩
  intro y hy
  rw [system_feasible]
  apply hi.2 _ (liftReal_spec A b hc _)
  rw [Rat.cast_div] at hy
  have h := liftReal_ball A b _ _ hy
  rwa [liftReal_project A b hi.1] at h

private theorem objective (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (c : Fin d → ℚ) (y : Fin (k A) → ℝ) :
    embed c ⬝ᵥ liftReal A b y = embed c ⬝ᵥ embed (offset A b) + embed (c ᵥ* N A) ⬝ᵥ y := by
  rw [liftReal,dotProduct_add,dotProduct_mulVec]
  simp [embed,vecMul,dotProduct]

theorem maximize_complete (c : Fin d → ℚ) (bp : 0 < B) (rp : 0 < ρ) (ep : 0 < ε)
    (ho : OuterBound (Feasible A b L) B)
    {z : Fin d → ℝ} (hi : RelativeInner A b L ρ z) :
    ∃ u, maximize A b L c B ρ ε = some u ∧ A *ᵥ u = b ∧ System.Feasible L (embed u) ∧
      ∀ x, Feasible A b L x → embed c ⬝ᵥ x ≤ embed c ⬝ᵥ embed u + ε := by
  have hc := (consistent_iff_real A b).mpr ⟨z,hi.1⟩
  obtain ⟨v,hv,_,opt⟩ := System.maximize_complete _ (c ᵥ* N A) bp
    (div_pos rp (stretch_pos A)) ep (reduced_outer hc ho) (reduced_inner hi)
  have h : maximize A b L c B ρ ε = some (lift A b v) := by simp [maximize,hc,hv]
  refine ⟨_,h,(maximize_sound h).1,(maximize_sound h).2,fun x hx => ?_⟩
  have left := objective A b c (project A x)
  rw [liftReal_project A b hx.1] at left
  have right := objective A b c (embed v)
  have eq : liftReal A b (embed v) = embed (lift A b v) := liftReal_cast A b v
  rw [eq] at right
  rw [left,right,add_assoc]
  exact add_le_add_right (opt (project A x) (project_feasible hx)) _

end MatrixAlgorithms.SDP.Equations
