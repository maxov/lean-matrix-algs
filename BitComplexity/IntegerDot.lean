import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Order.Basic

namespace BitComplexity.IntegerDot
open Finset

variable {n b : ℕ}

def Small (x : Fin n → ℤ) (b : ℕ) := ∀ i, (x i).natAbs < 2^b
def width (n b : ℕ) := 2*b + Nat.clog 2 (n+1) + 2
def signedBits (x : ℤ) := x.natAbs.size + 1
def dot (x y : Fin n → ℤ) := ∑ i, x i * y i

theorem product {x y : Fin n → ℤ} (hx : Small x b) (hy : Small y b) (i : Fin n) :
    (x i * y i).natAbs < 2^(2*b) := by
  rw [Int.natAbs_mul,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (hx i) (hy i)

theorem partialSum {x y : Fin n → ℤ} (hx : Small x b) (hy : Small y b)
    (s : Finset (Fin n)) :
    signedBits (∑ i ∈ s, x i * y i) ≤ width n b := by
  have bound : (∑ i ∈ s, x i * y i).natAbs ≤ s.card * 2^(2*b) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm (s.card * _)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (product hx hy i).le ih)
  have card : s.card < 2^Nat.clog 2 (n+1) :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (by simpa using card_le_univ s)) (Nat.le_pow_clog (by decide) _)
  have e := bound.trans_lt (Nat.mul_lt_mul_of_pos_right card (Nat.two_pow_pos _))
  rw [mul_comm,← pow_add] at e
  have := Nat.size_le.mpr e
  unfold signedBits width
  omega

theorem fits {x y : Fin n → ℤ} (hx : Small x b) (hy : Small y b) :
    signedBits (dot x y) ≤ width n b := partialSum hx hy univ

/-- Fixed-width sign followed by little-endian magnitude. The dot proof
uses the same encoding for products and all partial sums. -/
def encode (b : ℕ) (x : ℤ) : Bool × (Fin b → Bool) :=
  (decide (x < 0),fun i => x.natAbs.testBit i)

theorem injective {x y : ℤ} (hx : x.natAbs < 2^b) (hy : y.natAbs < 2^b)
    (equal : encode b x = encode b y) : x = y := by
  obtain ⟨sign,bits⟩ := Prod.mk.inj equal
  have mag : x.natAbs = y.natAbs := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < b
    · exact congrFun bits ⟨i,h⟩
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp h)
    rw [Nat.testBit_lt_two_pow (hx.trans_le le),Nat.testBit_lt_two_pow (hy.trans_le le)]
  simp only [decide_eq_decide] at sign
  omega

end BitComplexity.IntegerDot
