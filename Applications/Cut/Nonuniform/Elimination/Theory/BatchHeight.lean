import Applications.Cut.Nonuniform.Elimination.Theory.Height
import Applications.Cut.Nonuniform.Reduction.Theory.FromGram

/-! Entry heights control every distance of the computed Gram factor.
This argument only needs symmetry and positive semidefiniteness. -/
namespace SC
variable {b : ℕ}

theorem factor_height {V : Type} [Fintype V] [LinearOrder V] (G : V → V → ℚ)
    (sym : ∀ x y, G x y = G y x) (psd : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * G x y * f y)
    (small : ∀ x y, Small (G x y) (2^b)) (x y : V) :
    Small (distances (factor G).2 x y) (2^(4*b+3)) := by
  have e : distances (factor G).2 x y = G x x+G y y-2*G x y :=
    Rat.cast_injective (α := ℝ)
      ((coord_eq (factor G).2 x y).symm.trans (factor_distances G sym psd x y))
  rw [e,show G x x+G y y-2*G x y = G x x+G y y + -(G x y+G x y) by ring,
    show 4*b+3 = (b+b+1)+(b+b+1)+1 by omega]
  exact ((small x x).add (small y y)).add ((small x y).add (small x y)).neg

end SC
