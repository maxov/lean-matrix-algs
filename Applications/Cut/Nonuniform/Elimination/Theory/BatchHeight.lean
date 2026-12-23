import Applications.Cut.Nonuniform.Elimination.Theory.Height
import Applications.Cut.Nonuniform.Reduction.Theory.FromGram

/-! Entry heights control every distance of the computed Gram factor.
This argument only needs symmetry and positive semidefiniteness. -/
namespace SC
variable {B C b : ℕ} {x y : ℚ}

theorem Small.mono (hx : Small x B) (h : B ≤ C) : Small x C :=
  ⟨hx.1.trans h,hx.2.trans h⟩

theorem Small.add (hx : Small x (2^b)) (hy : Small y (2^b)) :
    Small (x+y) (2^(b+b+1)) := by
  rw [← Rat.num_divInt_den x,← Rat.num_divInt_den y,Rat.divInt_add_divInt _ _
    (Int.natCast_ne_zero.mpr x.den_ne_zero) (Int.natCast_ne_zero.mpr y.den_ne_zero),
    Rat.divInt_eq_div,pow_succ,pow_add]
  refine small_frac _ _ (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_ne_zero)
    (Int.natCast_ne_zero.mpr y.den_ne_zero)) ?_ ?_
  · apply le_trans (Int.natAbs_add_le ..)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hy.1 hx.2)
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_two]
    exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right ..)

theorem Small.neg (hx : Small x B) : Small (-x) B := by
  simpa [Small] using hx

theorem Small.le (hx : Small x B) : x ≤ B := by
  rw [← Rat.num_div_den x,div_le_iff₀ (Nat.cast_pos.mpr x.den_pos)]
  have h : x.num ≤ (B:ℤ) := by have := hx.1; omega
  exact (show (x.num : ℚ) ≤ B by exact_mod_cast h).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast x.den_pos))

theorem Small.ratio (hx : Small x B) (hy : Small y B) : x/y ≤ ((B*B : ℕ) : ℚ) := by
  by_cases h : y = 0
  · rw [h,div_zero]; positivity
  exact (small_div hx hy h).le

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
