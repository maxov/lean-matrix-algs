module
public import Foundations.Approximation.Root
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Log

/-!
# Lower square roots with relative accuracy

Scaling x by (x+1)² puts every nonnegative input in the unit interval.
A dyadic lower approximation at absolute tolerance δ times the normalized
input then provides relative error δ for the square after rescaling.
-/
@[expose] public section
noncomputable section
namespace RAMLib.Approximation.Root
variable {x δ W : ℝ}

def normalized (x : ℝ) := x / ((x+1)*(x+1))

/-- Only this exponent and its successor need fit a machine word. -/
def bits (δ x : ℝ) := Nat.clog 2 ⌈1 / (δ * normalized x)⌉₊

def relative (δ x : ℝ) := lower (normalized x) (bits δ x + 1) * (x+1)

theorem normalized_le (hx : 0 ≤ x) : normalized x ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (x+1)*(x+1))).mpr
  nlinarith

theorem normalized_nonneg (hx : 0 ≤ x) : 0 ≤ normalized x :=
  div_nonneg hx (by positivity)

theorem relative_nonneg (δ : ℝ) (hx : 0 ≤ x) : 0 ≤ relative δ x :=
  mul_nonneg (nonneg ..) (by positivity)

theorem relative_upper (δ : ℝ) (hx : 0 ≤ x) : relative δ x ^ 2 ≤ x := by
  rw [relative, mul_pow]
  have bound := pow_le_pow_left₀ (nonneg ..)
    (bracket (normalized_nonneg hx) (normalized_le hx) (bits δ x + 1)).1 2
  rw [Real.sq_sqrt (normalized_nonneg hx)] at bound
  rw [sq (x+1)]
  exact (le_div_iff₀ (by positivity : 0 < (x+1)*(x+1))).mp bound

theorem relative_lower (hd : 0 < δ) (hx : 0 ≤ x) : (1-δ)*x ≤ relative δ x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hp
  · simpa using sq_nonneg (relative δ 0)
  have q : 0 < normalized x := by unfold normalized; positivity
  have tol : ((2:ℝ)^bits δ x)⁻¹ ≤ δ * normalized x := by
    apply inv_le_of_inv_le₀ (by positivity)
    rw [← one_div]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two ⌈1/(δ*normalized x)⌉₊)
  have near := (abs_le.mp ((square_error q.le (normalized_le hp.le) (bits δ x)).trans tol)).1
  have scale : (1-δ)*normalized x ≤ (lower (normalized x) (bits δ x + 1))^2 := by
    linarith
  rw [relative, mul_pow, sq (x+1)]
  rw [normalized, ← mul_div_assoc] at scale
  exact (div_le_iff₀ (by positivity : 0 < (x+1)*(x+1))).mp scale

/-- Zero entries take zero exponent bits. For nonzero entries in [1/W,W]
the precision is logarithmic in W and the inverse tolerance. -/
theorem bits_le (hd : 0 < δ) (hx : 0 ≤ x)
    (size : 0 < x → x ≤ W ∧ 1 ≤ W*x) :
    bits δ x ≤ Nat.clog 2 ⌈4*W/δ⌉₊ := by
  rcases hx.eq_or_lt with rfl|hp
  · simp [bits, normalized]
  obtain ⟨hi,lo⟩ := size hp
  have bound : (x+1)^2 ≤ 4*W*x := by
    have mid : 2*x ≤ x^2 + 1 := by nlinarith [sq_nonneg (x-1)]
    linarith [mul_le_mul_of_nonneg_right hi hp.le]
  refine Nat.clog_monotone 2 (Nat.ceil_mono ?_)
  rw [normalized, ← sq]
  field_simp
  linarith only [bound]

end RAMLib.Approximation.Root
