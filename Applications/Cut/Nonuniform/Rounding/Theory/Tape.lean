import Applications.Cut.Nonuniform.Elimination.Theory.Growth
import Applications.Cut.Nonuniform.Relaxation.Theory.Density

/-! Explicit uniform Boolean arrays, seed length and error amplification. -/
namespace SC
open Finset
variable {V : Type} [Fintype V] [LinearOrder V]

def tapeLength (Q : V → V → ℚ) :=
  (factor Q).1 + (rationalScales (distances (factor Q).2)).card

def unpack (Q : V → V → ℚ) : (Fin (tapeLength Q) → Bool) ≃ GramSeed Q :=
  let S := rationalScales (distances (factor Q).2)
  let a := (@finSumFinEquiv (factor Q).1 S.card).symm.arrowCongr (Equiv.refl Bool)
  let b := Equiv.sumArrowEquivProdArrow (Fin (factor Q).1) (Fin S.card) Bool
  let c := (Equiv.refl (Fin (factor Q).1 → Bool)).prodCongr
    ((S.orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl Bool))
  (a.trans b).trans c

def fromBits (Q C D : V → V → ℚ) {m : ℕ}
    (w : Fin m → Fin (tapeLength Q) → Bool) : Finset V :=
  roundGram Q C D (fun i => unpack Q (w i))

def bitBound (n b : ℕ) := 3*n*(2*minorBits n b + 1) + n*n

/-- The length bound only needs symmetry and entry sizes, even on empty inputs. -/
theorem tapeLength_le (Q : V → V → ℚ) (hs : ∀ x y, Q x y = Q y x)
    (b : ℕ) (hb : ∀ x y, Small (Q x y) (2^b)) :
    tapeLength Q ≤ bitBound (Fintype.card V) b :=
  Nat.add_le_add (factor_polynomial Q hs b hb) (rationalScales_card _)

theorem polynomial_randomness (Q D : V → V → ℚ) (h : Ready D Q)
    (_hn : 2 ≤ Fintype.card V) (b : ℕ) (hb : ∀ x y, Small (Q x y) (2^b)) :
    tapeLength Q ≤ bitBound (Fintype.card V) b :=
  tapeLength_le Q h.symm b hb

theorem tape_success (C D Q : V → V → ℚ) (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hn : 2 ≤ Fintype.card V) (h : Ready D Q) {B : ℝ} (hb : (gramCost C Q : ℝ) ≤ B) (m : ℕ) :
    1 - (1 - 1/67108864)^m ≤ prob (fun w : Fin m → Fin (tapeLength Q) → Bool =>
      achieves C D B (fromBits Q C D w)) := by
  classical
  let e := (Equiv.refl (Fin m)).arrowCongr (unpack Q)
  have hu := guaranteed_rounding C D Q hc hw hn h hb m
  apply hu.trans
  exact (prob_comp_equiv e _).symm.le

theorem error_bound (t : ℕ) :
    (1 - (1:ℝ)/67108864)^(67108864*t) ≤ (1/2:ℝ)^t := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (pow_nonneg (by norm_num) _)
  have h := Real.one_sub_div_pow_le_exp_neg (n := 67108864) (t := 1) (by norm_num)
  rw [Nat.cast_ofNat, Real.exp_neg] at h
  refine h.trans ?_
  rw [inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [Real.add_one_le_exp 1]

/-- Independent arrays of fair bits give exponentially small failure.
The repetition count is a worst-case bound with deliberately loose constants. -/
theorem high_probability (C D Q : V → V → ℚ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hn : 2 ≤ Fintype.card V) (h : Ready D Q) {B : ℝ} (hb : (gramCost C Q : ℝ) ≤ B) (t : ℕ) :
    1 - (1/2:ℝ)^t ≤ prob (fun w : Fin (67108864*t) → Fin (tapeLength Q) → Bool =>
      achieves C D B (fromBits Q C D w)) :=
  (sub_le_sub_left (error_bound t) 1).trans (tape_success C D Q hc hw hn h hb _)

end SC
