/- Prices, sketches and test scores, lecture pp. 18, 19 and 22. -/
import Algorithms.Cut.Common.Theory.Certificate

namespace UniformCut.Pricing
open Std Lean.Grind CutCertificate
variable {R : Type} [CommRing R]
variable {E J : Type}

def sketch (r : R) := (2*r+2) * (2*r+2)

def score (es : List E) (q : J → E → R) (f : E → R) (j : J) :=
  total es (fun e => q j e * f e)

theorem mixture (es : List E) (js : List J) (q : J → E → R) (p : J → R) (z : E → R) :
    total js (fun j => p j * score es q z j) =
    total es (fun e => (total js (fun j => p j * q j e)) * z e) := by
  have point : ∀ j, p j * score es q z j = total es (fun e => p j * q j e * z e) := by
    intro j
    unfold score
    simp only [Semiring.mul_assoc, total_scale]
  simp only [point]
  rw [total_swap js es (fun j e => p j * q j e * z e)]
  congr 1
  funext e
  rw [CommRing.mul_comm _ (z e), ← total_scale]
  congr 1
  funext j
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem inflate {x r : R} (hx : 0 ≤ x) (lo : x ≤ 2*r+2) (hi : r ≤ 2*x+1) :
    x*x ≤ sketch r ∧ sketch r ≤ 32 * (x*x+1) := by
  have h₀ : 0 ≤ 2*r+2 := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left lo hx
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right lo h₀
  have h₃ : 2*r+2 ≤ 4*x+4 := by grind
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₃ h₀
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 4*x+4 by grind)
  have sq := OrderedRing.sq_nonneg (a := x-1)
  unfold sketch
  grind

theorem score_pair (es : List E) (q : J → E → R) (load r : E → R)
    (nonneg : ∀ j e, 0 ≤ q j e) (positive : ∀ e, 0 ≤ load e)
    (lo : ∀ e, load e ≤ 2*r e+2) (hi : ∀ e, r e ≤ 2*load e+1) (j : J) :
    0 ≤ score es q (fun e => load e * load e) j ∧
    score es q (fun e => load e * load e) j ≤ score es q (fun e => sketch (r e)) j := by
  constructor
  · have h := total_mono es (fun e => OrderedRing.mul_nonneg (nonneg j e)
        (OrderedRing.mul_nonneg (positive e) (positive e)))
    rw [total_zero es _ (fun _ => rfl)] at h
    exact h
  · exact total_mono es (fun e => OrderedRing.mul_le_mul_of_nonneg_left
      (inflate (positive e) (lo e) (hi e)).1 (nonneg j e))

/-- A price-weighted second moment bounds the actual update. No independence
    of different edges' estimates is needed. -/
theorem average (es : List E) (js : List J) (q : J → E → R) (p : J → R)
    (lam load r : E → R) (unit : total es lam = 1) (price : ∀ e, 0 ≤ lam e)
    (floor : ∀ e, total js (fun j => p j * q j e) ≤ 2 * lam e)
    (moment : total es (fun e => lam e * (load e * load e)) ≤ 1)
    (positive : ∀ e, 0 ≤ load e)
    (lo : ∀ e, load e ≤ 2*r e+2) (hi : ∀ e, r e ≤ 2*load e+1) :
    total js (fun j => p j * score es q (fun e => sketch (r e)) j) ≤ 128 := by
  rw [mixture]
  have point : ∀ e, (total js (fun j => p j * q j e)) * sketch (r e) ≤
      64 * (lam e * (load e * load e) + lam e) := by
    intro e
    have hs : 0 ≤ sketch (r e) := by
      have := OrderedRing.sq_nonneg (a := 2*r e+2)
      unfold sketch
      grind
    have a := OrderedRing.mul_le_mul_of_nonneg_right (floor e) hs
    have b := OrderedRing.mul_le_mul_of_nonneg_left (inflate (positive e) (lo e) (hi e)).2 (price e)
    grind
  have h := total_mono es point
  rw [total_scale, total_add, unit] at h
  grind

theorem half_price (es : List E) (js : List J) (q : J → E → R) (p : J → R)
    (base lam : E → R) (basePos : ∀ e, 0 ≤ base e) (baseOne : total es base = 1)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (pp : ∀ j, 0 ≤ p j) (pu : total js p = 1)
    (formula : ∀ e, 2*lam e = base e + total js (fun j => p j * q j e)) :
    total es lam = 1 ∧ (∀ e, 0 ≤ lam e) ∧
    (∀ e, total js (fun j => p j*q j e) ≤ 2 * lam e) := by
  have im : total es (fun e => total js (fun j => p j * q j e)) = 1 := by
    rw [total_swap es js (fun e j => p j * q j e)]
    simp only [total_scale, qu, Semiring.mul_one, pu]
  refine ⟨?_, ?_, ?_⟩
  · have he := congrArg (total es) (funext formula)
    rw [total_scale, total_add, baseOne, im] at he
    grind
  · intro e
    have hp := total_mono js (fun j => OrderedRing.mul_nonneg (pp j) (qp j e))
    rw [total_zero js _ (fun _ => rfl)] at hp
    have := formula e
    have := basePos e
    grind
  · intro e
    have := formula e
    have := basePos e
    grind

end UniformCut.Pricing
