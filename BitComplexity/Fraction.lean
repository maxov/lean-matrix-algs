import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BitComplexity

/-- Unreduced sign-magnitude numerator and positive denominator. Every
0/d represents zero. No sign or gcd normalization is charged implicitly. -/
structure Fraction where
  num : ℤ
  den : ℕ
  pos : 0 < den

namespace Fraction
def value (x : Fraction) : ℚ := x.num / (x.den : ℚ)
def zero : Fraction := ⟨0,1,by decide⟩
def cross (x y : Fraction) := x.num * y.den
def add (x y : Fraction) : Fraction :=
  ⟨x.cross y + y.cross x,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
def neg (x : Fraction) : Fraction := ⟨-x.num,x.den,x.pos⟩
def sub (x y : Fraction) := x.add y.neg
def mul (x y : Fraction) : Fraction :=
  ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩
def inv (x : Fraction) : Fraction :=
  if h : x.num = 0 then zero else
    ⟨if x.num < 0 then -(x.den : ℤ) else x.den,x.num.natAbs,Int.natAbs_pos.mpr h⟩
def div (x y : Fraction) := x.mul y.inv
def equal (x y : Fraction) := decide (x.cross y = y.cross x)
def below (x y : Fraction) := decide (x.cross y < y.cross x)

variable (x y : Fraction)

theorem positive : 0 < (x.den : ℚ) := by exact_mod_cast x.pos

theorem value_add : (x.add y).value = x.value + y.value := by
  simp [value,add,cross]
  have := x.positive
  have := y.positive
  field_simp

theorem value_neg : x.neg.value = -x.value := by simp [value,neg,neg_div]
theorem value_sub : (x.sub y).value = x.value - y.value := by
  rw [sub,value_add,value_neg,sub_eq_add_neg]

theorem value_mul : (x.mul y).value = x.value * y.value := by
  simp [value,mul,div_mul_div_comm]

theorem value_inv : x.inv.value = x.value⁻¹ := by
  unfold inv
  split
  next h => simp [value,zero,h]
  next h =>
    simp only [value,inv_div]
    split
    next hn =>
      have e : (x.num.natAbs : ℚ) = -(x.num : ℚ) := by
        rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos hn.le,Int.cast_neg]
      rw [e,Int.cast_neg,Int.cast_natCast,neg_div_neg_eq]
    next hn =>
      have e : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
        rw [← Int.cast_natCast,Int.natAbs_of_nonneg (not_lt.mp hn)]
      rw [e,Int.cast_natCast]

theorem value_div : (x.div y).value = x.value / y.value := by
  rw [div,value_mul,value_inv,div_eq_mul_inv]

theorem equal_spec : x.equal y = true ↔ x.value = y.value := by
  rw [equal,decide_eq_true_eq,value,value,div_eq_div_iff x.positive.ne' y.positive.ne']
  unfold cross
  norm_cast

theorem below_spec : x.below y = true ↔ x.value < y.value := by
  rw [below,decide_eq_true_eq,value,value,div_lt_div_iff₀ x.positive y.positive]
  unfold cross
  norm_cast

def Fits (b : ℕ) := x.num.natAbs < 2^b ∧ x.den < 2^b

variable {x y} {b c : ℕ}

theorem Fits.cross_bound (h : x.Fits b) (g : y.Fits c) :
    (x.cross y).natAbs < 2^(b+c) := by
  rw [cross,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt h.1 g.2

theorem Fits.mul_bound (h : x.Fits b) (g : y.Fits c) : (x.mul y).Fits (b+c) := by
  simp only [Fits,mul,Int.natAbs_mul,pow_add]
  exact ⟨Nat.mul_lt_mul_of_lt_of_lt h.1 g.1,Nat.mul_lt_mul_of_lt_of_lt h.2 g.2⟩

theorem Fits.add_bound (h : x.Fits b) (g : y.Fits c) : (x.add y).Fits (b+c+1) := by
  have a := h.cross_bound g
  have d := g.cross_bound h
  rw [add_comm c b] at d
  have e := (h.mul_bound g).2
  simp only [Fits,add,pow_succ]
  exact ⟨(Int.natAbs_add_le _ _).trans_lt (by omega),by change x.den * y.den < _ at e; omega⟩

theorem Fits.neg_bound (h : x.Fits b) : x.neg.Fits b := by simpa [neg,Fits] using h
theorem Fits.sub_bound (h : x.Fits b) (g : y.Fits c) : (x.sub y).Fits (b+c+1) :=
  h.add_bound g.neg_bound

theorem Fits.inv_bound (h : x.Fits b) : x.inv.Fits b := by
  unfold inv
  split
  · exact ⟨Nat.two_pow_pos _,lt_of_le_of_lt x.pos h.2⟩
  simp only [Fits]
  split <;> simp [h.1,h.2]

theorem Fits.div_bound (h : x.Fits b) (g : y.Fits c) : (x.div y).Fits (b+c) :=
  h.mul_bound g.inv_bound

def squareFromTwo : ℕ → Fraction
  | 0 => ⟨2,1,by decide⟩
  | k+1 => let x := squareFromTwo k; x.mul x

theorem growth (k : ℕ) :
    (squareFromTwo k).num.natAbs = 2^(2^k) ∧ (squareFromTwo k).den = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [squareFromTwo,mul,Int.natAbs_mul,ih.1,ih.2,one_mul,pow_succ,← pow_add]
    simp [mul_two]

theorem growth_bits (k : ℕ) : (squareFromTwo k).num.natAbs.size = 2^k + 1 := by
  rw [(growth k).1,Nat.size_pow]

end Fraction
end BitComplexity
