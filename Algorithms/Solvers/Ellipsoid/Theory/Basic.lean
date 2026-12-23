module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A rational ellipsoid represented by its center and an affine image
of the real unit ball. A query either accepts the center or returns
a rational normal, pointing away from the retained half space. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix
variable {d : ℕ}

abbrev Oracle (d : ℕ) := (Fin d → ℚ) → Option (Fin d → ℚ)

structure State (d : ℕ) where
  center : Fin d → ℚ
  factor : Matrix (Fin d) (Fin d) ℚ

def initial (d : ℕ) (R : ℚ) : State d := ⟨0,R • 1⟩

/-- Accuracy is measured by the exponent in the ratio of the outer and
inner radii. -/
def iterations (d b : ℕ) := 2048 * d * d * (b + d + 1)

noncomputable section

def embed (v : Fin d → ℚ) : Fin d → ℝ := fun i => (v i : ℝ)

/-- A zero normal can certify an empty target. Membership in the target
need not be decidable, and acceptance may use a larger set. -/
def Separates (oracle : Oracle d) (K : (Fin d → ℝ) → Prop) :=
  ∀ c a, oracle c = some a → ∀ x, K x → a ≠ 0 ∧ embed a ⬝ᵥ (x - embed c) ≤ 0

def State.linear (e : State d) := e.factor.map (Rat.castHom ℝ)

def State.Contains (e : State d) (x : Fin d → ℝ) :=
  ∃ u, u ⬝ᵥ u ≤ 1 ∧ x = embed e.center + e.linear *ᵥ u

theorem embed_sub (v w : Fin d → ℚ) : embed (v-w) = embed v - embed w := by
  ext
  simp [embed]

theorem embed_smul (c : ℚ) (v : Fin d → ℚ) : embed (c • v) = (c : ℝ) • embed v := by
  ext
  simp [embed]

theorem embed_dot (v w : Fin d → ℚ) : ((v ⬝ᵥ w : ℚ) : ℝ) = embed v ⬝ᵥ embed w := by
  simp [embed,dotProduct]

theorem embed_mulVec (M : Matrix (Fin d) (Fin d) ℚ) (v : Fin d → ℚ) :
    embed (M *ᵥ v) = M.map (Rat.castHom ℝ) *ᵥ embed v := by
  ext
  simp [embed,mulVec,dotProduct]

theorem embed_vecMul (v : Fin d → ℚ) (M : Matrix (Fin d) (Fin d) ℚ) :
    embed (v ᵥ* M) = embed v ᵥ* M.map (Rat.castHom ℝ) := by
  ext
  simp [embed,vecMul,dotProduct]

end
end MatrixAlgorithms.Ellipsoid
