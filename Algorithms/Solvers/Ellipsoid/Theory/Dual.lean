module

public import Algorithms.Solvers.Ellipsoid.Theory.Contracts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A dual search in the space of normals. Feasible directions have
unit-ball norm and separate the entire target by at least 3δ. A direction
accepted by the oracle separates the δ-inner region strictly. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d : ℕ} {opt : Oracle d} {K : (Fin d → ℝ) → Prop}
    {δ : ℚ} {y v : Fin d → ℚ}

def Gap (K : (Fin d → ℝ) → Prop) (y : Fin d → ℝ) (t : ℝ) (u : Fin d → ℝ) :=
  u ⬝ᵥ u ≤ 1 ∧ ∀ x, K x → t ≤ u ⬝ᵥ (y-x)

private theorem normal_valid (v : Fin d → ℚ) {w : Fin d → ℝ}
    (le : embed v ⬝ᵥ w < 0) : embed (normalize v) ⬝ᵥ w < 0 := by
  obtain ⟨p,all,_⟩ := maximum_spec v
  have nz : maximum v ≠ 0 := by
    intro h
    have zero : v = 0 := funext fun i => abs_nonpos_iff.mp ((all i).trans_eq h)
    simp [zero,embed,dotProduct] at le
  have eq : embed (normalize v) = ((maximum v:ℝ)⁻¹) • embed v := by
    ext
    simp [normalize,nz,embed,div_eq_inv_mul]
  rw [eq,smul_dotProduct,smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Rat.cast_pos.mpr (lt_of_le_of_ne p (Ne.symm nz)))) le

theorem normalOracle_accept (dp : 0 < δ) (good : WeakOptimization opt K δ)
    (ok : normalOracle opt δ y v = none) :
    ∀ x, Inner K δ x → embed (normalize v) ⬝ᵥ (x-embed y) < 0 := by
  intro x hx
  have spec := good v
  unfold WeakMaximum at spec
  unfold normalOracle at ok
  split at ok
  · contradiction
  cases hit : opt v with
  | none =>
    rw [hit] at spec
    exact False.elim (spec x hx)
  | some z =>
    rw [hit] at spec ok
    simp only at ok
    split at ok
    next cut =>
      apply normal_valid
      have le := Rat.cast_le (K := ℝ) |>.mpr cut
      rw [Rat.cast_mul,Rat.cast_ofNat,embed_dot,embed_sub,dotProduct_sub] at le
      rw [dotProduct_sub]
      linarith only [le,spec.2 x hx,Rat.cast_pos (K := ℝ) |>.mpr dp]
    · contradiction

theorem normalOracle_separates (dp : 0 < δ) (good : WeakOptimization opt K δ) (y : Fin d → ℚ) :
    Separates (normalOracle opt δ y) (Gap K (embed y) (3*δ)) := by
  intro v a hit u hu
  have neg : embed a ⬝ᵥ (u-embed v) < 0 := by
    unfold normalOracle at hit
    split at hit
    next long =>
      cases hit
      have large := Rat.cast_lt (K := ℝ) |>.mpr long
      rw [Rat.cast_one,embed_dot] at large
      have nn : 0 ≤ (u-embed v) ⬝ᵥ (u-embed v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u (embed v)] at nn
      rw [dotProduct_sub]
      linarith only [hu.1,large,nn]
    next =>
      split at hit
      · contradiction
      next z eq =>
        split at hit
        · contradiction
        next low =>
          cases hit
          have spec := good v
          unfold WeakMaximum at spec
          rw [eq] at spec
          obtain ⟨x,kx,hx⟩ := spec.1
          have near := (abs_le.mp (dot_bound zero_le_one (Rat.cast_pos.mpr dp).le
            (show u ⬝ᵥ u ≤ (1:ℝ)^2 by simpa using hu.1) hx)).2
          rw [one_mul,dotProduct_sub] at near
          have gap := hu.2 x kx
          rw [dotProduct_sub] at gap
          have small := Rat.cast_lt (K := ℝ) |>.mpr (lt_of_not_ge low)
          rw [Rat.cast_mul,Rat.cast_ofNat,embed_dot,embed_sub,dotProduct_sub] at small
          rw [embed_sub,dotProduct_sub,dotProduct_comm _ u,dotProduct_comm _ (embed v),
            dotProduct_sub,dotProduct_sub]
          linarith only [small,gap,near]
  refine ⟨?_,neg.le⟩
  intro zero
  simp [zero,embed,dotProduct] at neg

end MatrixAlgorithms.Ellipsoid
