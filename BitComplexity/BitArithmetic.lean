import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BitComplexity.Bit
abbrev Bits := List Bool

def value : Bits → ℕ
  | [] => 0
  | b::xs => b.toNat + 2*value xs

theorem size (x : Bits) : value x < 2^x.length := by
  induction x with
  | nil => decide
  | cons a x ih => rw [value,List.length_cons,pow_succ]; cases a <;> simp <;> omega

def low (a b c : Bool) := (a ^^ b) ^^ c
def carry (a b c : Bool) := (a && b) || (a && c) || (b && c)

theorem fullAdder (a b c : Bool) :
    (low a b c).toNat + 2*(carry a b c).toNat = a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Retain leading zeroes. Every recursive step traverses one column. -/
def plus : Bits → Bits → Bool → Bits
  | [],[],c => if c then [true] else []
  | a::x,[],c => low a false c :: plus x [] (carry a false c)
  | [],b::y,c => low false b c :: plus [] y (carry false b c)
  | a::x,b::y,c => low a b c :: plus x y (carry a b c)
termination_by x y _ => x.length+y.length

theorem plus_value (x y : Bits) (c : Bool) :
    value (plus x y c) = value x + value y + c.toNat := by
  induction x, y, c using plus.induct with
  | case1 => simp [plus,value]
  | case2 => simp_all [plus,value]
  | case3 a x c ih =>
    have h := fullAdder a false c
    simp only [plus,value,ih,Bool.toNat_false] at *
    omega
  | case4 b y c ih =>
    have h := fullAdder false b c
    simp only [plus,value,ih,Bool.toNat_false] at *
    omega
  | case5 a x b y c ih =>
    have := fullAdder a b c
    simp only [plus,value,ih]
    omega

theorem plus_width (x y : Bits) (c : Bool) (w : ℕ)
    (hx : x.length ≤ w) (hy : y.length ≤ w) (h : value (plus x y c) < 2^w) :
    (plus x y c).length ≤ w := by
  induction w generalizing x y c with
  | zero =>
    simp at hx hy
    subst x y
    cases c <;> simp [plus,value] at *
  | succ w ih =>
    rw [pow_succ] at h
    cases x <;> cases y
    · cases c <;> simp [plus]
    all_goals
      rw [plus] at h ⊢
      rw [value] at h
      simp only [List.length_cons] at hx hy ⊢
      exact Nat.succ_le_succ (ih _ _ _ (by first | exact Nat.zero_le _ | omega)
        (by first | exact Nat.zero_le _ | omega) (by omega))

/-- Mathematical model of a shifted multiply-accumulate. -/
def mac : Bits → Bits → Bits → Bits
  | [],_,a => a
  | b::x,y,a => mac x (false::y) (if b then plus y a false else a)

theorem mac_value (x y a : Bits) : value (mac x y a) = value a + value x * value y := by
  induction x generalizing y a with
  | nil => simp [mac,value]
  | cons b x ih =>
    cases b <;> simp [mac,ih,value,plus_value] <;> ring

theorem mac_width (x y a : Bits) (w : ℕ) (len : x.length+y.length ≤ w)
    (ha : a.length ≤ w) (fit : value a + value x * value y < 2^w) :
    (mac x y a).length ≤ w := by
  induction x generalizing y a with
  | nil => exact ha
  | cons b x ih =>
    have e : value (if b then plus y a false else a) + value x * value (false::y) =
        value a + value (b::x) * value y := by
      cases b <;> simp [plus_value,value] <;> ring
    rw [mac]
    apply ih _ _ (by simp only [List.length_cons] at *; omega) _ (e.trans_lt fit)
    split
    next h =>
      rw [ite_eq_left h] at e
      apply plus_width _ _ _ _ (by omega) ha
      omega
    exact ha

end BitComplexity.Bit
