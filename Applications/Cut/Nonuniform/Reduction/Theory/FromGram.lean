import Applications.Cut.Nonuniform.Rounding.Theory.Repeat
import Applications.Cut.Nonuniform.Elimination.Theory.Eliminate
import Applications.Cut.Nonuniform.Relaxation.Theory.Matrix

/-!
# Executable rounding from a rational Gram matrix

The matrix need not be normalized. Its demand-weighted length must be positive.
The linear order on the vertices supplies an enumeration for elimination.
-/
namespace SC
variable {V : Type} [Fintype V] [LinearOrder V]

abbrev GramSeed (Q : V → V → ℚ) := Seed (factor Q).2

def roundGram (Q C D : V → V → ℚ) {m : ℕ} (w : Fin m → GramSeed Q) : Finset V :=
  repeatCut (factor Q).2 C D w

/-- From an exact rational Gram matrix to a cut, including the random trials and
choice of the best successful threshold. No SDP solver is assumed by the proof. -/
theorem gram_rounding (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x)
    (hq : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (ht : ∀ x y z, gramDist Q x z ≤ gramDist Q x y + gramDist Q y z)
    (hn : 2 ≤ Fintype.card V) (C D : V → V → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hp : 0 < cost (realWeights D) (gramDist Q)) (m : ℕ) :
    1 - (1 - 1/67108864)^m ≤
    prob (fun w : Fin m → GramSeed Q => wins (realWeights C) (realWeights D)
      (gramDist Q) (roundGram Q C D w)) := by
  let v := (factor Q).2
  have he : realWeights (distances v) = gramDist Q :=
    funext fun x => funext fun y => (coord_eq v x y).symm.trans (factor_distances Q hs hq x y)
  rw [← he] at ht hp ⊢
  refine repeat_success v ?_ hn C D hc hw hp m
  intro x y z
  have h := ht x y z
  unfold realWeights at h
  exact_mod_cast h

end SC
