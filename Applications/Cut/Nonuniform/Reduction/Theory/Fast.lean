import Applications.Cut.Nonuniform.Reduction.Theory.RationalScore
import Applications.Cut.Nonuniform.Reduction.Theory.Frequencies

/-!
Exact rational smoothing from a distance matrix. Compute one entry index
per vertex and weight each distinct outer ball by its interval length.
The grid length is used in arithmetic and comparisons only.
-/

open Finset
namespace SC

variable {V : Type}

/-- First nonnegative grid index at which the ball about `x` contains `z`. -/
def fastIndex (d : V → V → ℚ) (x : V) (r : ℚ) (m : ℕ) (z : V) : ℕ :=
  ⌈(d x z - r) / (r / m)⌉₊

theorem fastIndex_cast (d : V → V → ℚ) (x : V) (r : ℚ) (m : ℕ) :
    fastIndex d x r m = gridIndex (fun x y => (d x y : ℝ)) x r ((r : ℝ) / m) := by
  funext z
  apply eq_of_forall_ge_iff
  intro i
  rw [fastIndex, gridIndex, Nat.ceil_le, Nat.ceil_le, ← Rat.cast_le (K := ℝ)]
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]

variable [Fintype V]

/-- The inner ball used for the local mean. -/
def fastInner (d : V → V → ℚ) (z : V) (r : ℚ) : Finset V :=
  univ.filter fun y => d z y ≤ 4 * r

theorem fastInner_cast (d : V → V → ℚ) (z : V) (r : ℚ) :
    fastInner d z r = ball (fun x y => (d x y : ℝ)) z (4 * (r : ℝ)) := by
  ext y
  simp only [fastInner, ball, mem_filter, mem_univ, true_and]
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_ofNat]

variable [DecidableEq V]

/-- Evaluate the averaged midrange over the distinct balls only. -/
def fastScore (d : V → V → ℚ) (r : ℚ) (m : ℕ) (f : V → ℚ) (x : V) : ℚ :=
  let k := fastIndex d x r m
  let X := fun z => rationalMean (fastInner d z r) f
  ∑ B ∈ gridSupport k m,
    ((gridStop k m B - B.sup k : ℕ) : ℚ) / m * rationalMidpoint B X

/-- The number of summands is bounded independently of the grid length. -/
theorem fastScore_size (d : V → V → ℚ) (r : ℚ) (m : ℕ) (x : V) :
    (gridSupport (fastIndex d x r m) m).card ≤ Fintype.card V :=
  card_image_le.trans ((card_filter_le _ _).trans_eq card_univ)

/-- Exact equality with the real smoothing operator on the given grid. -/
theorem fastScore_cast (d : V → V → ℚ) (hd : Valid (fun x y => (d x y : ℝ)))
    (r : ℚ) (hr : 0 < r) (m : ℕ) (g : Grid V) (hm : g.m = m)
    (hg : ∀ x i, g.sets x i = ball (fun x y => (d x y : ℝ)) x
      ((r : ℝ) + (i.val : ℝ) * ((r : ℝ) / m))) (f : V → ℚ) (x : V) :
    (fastScore d r m f x : ℝ) =
      smooth (fun x y => (d x y : ℝ)) r g (fun z => (f z : ℝ)) x := by
  subst m
  let X := fun z => rationalMean (fastInner d z r) f
  have hr' : 0 < (r : ℝ) := Rat.cast_pos.mpr hr
  have hδ : 0 < (r : ℝ) / g.m := div_pos hr' (Nat.cast_pos.mpr g.pos)
  refine Eq.trans ?_ (Eq.trans
    (ball_grid_compress hd x hr'.le hδ g.m (fun B => (rationalMidpoint B X : ℝ))).symm ?_)
  · simp only [fastScore, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
      fastIndex_cast, X]
  · refine congrArg av (funext fun i => ?_)
    rw [← hg x i, rationalMidpoint_cast (g.ne x i) X]
    simp only [X, rationalMean_cast, fastInner_cast]

end SC
