import Algorithms.Machine.Compilation.Rules
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

namespace BitComplexity.Wire
open Proc

variable {X : Type} [Format X]

namespace Proc

def plus : Proc (fun z : ℕ × ℕ => z.1 + z.2) :=
  inc.iter.change (by
    rintro ⟨n,m⟩
    dsimp
    induction n with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih]; omega)

def minus : Proc (fun z : ℕ × ℕ => z.1 - z.2) :=
  (((snd ℕ ℕ).pair (fst ℕ ℕ)).thenDo pred.iter).change (by
    rintro ⟨n,m⟩
    dsimp
    induction m with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih]; rw [Nat.pred_eq_sub_one]; omega)

def times : Proc (fun z : ℕ × ℕ => z.1 * z.2) :=
  (((fst ℕ ℕ).pair ((snd ℕ ℕ).pair (const _ 0))).thenDo
    (((fst ℕ ℕ).pair plus).iter.thenDo (snd ℕ ℕ))).change (by
      rintro ⟨n,m⟩
      suffices ((fun z : ℕ × ℕ => (z.1,z.1+z.2))^[n] (m,0)) = (m,n*m) from
        congrArg Prod.snd this
      induction n with
      | zero => simp
      | succ i ih => rw [Function.iterate_succ_apply',ih,Nat.succ_mul,add_comm])

variable {f g : X → ℕ}
def add (x : Proc f) (y : Proc g) := (x.pair y).thenDo plus
def sub (x : Proc f) (y : Proc g) := (x.pair y).thenDo minus
def mul (x : Proc f) (y : Proc g) := (x.pair y).thenDo times
def lt (x : Proc f) (y : Proc g) : Proc (fun z => decide (f z < g z)) :=
  ((x.thenDo inc |>.sub y).thenDo zeroTest).change (by intro; simp; omega)
def eq (x : Proc f) (y : Proc g) : Proc (fun z => decide (f z = g z)) :=
  (((x.sub y).add (y.sub x)).thenDo zeroTest).change (by intro z; apply decide_eq_decide.mpr; dsimp; omega)
def both {p q : X → Bool} (x : Proc p) (y : Proc q) : Proc (fun z => p z && q z) :=
  (x.cond y (const X false)).change (by intro z; cases p z <;> rfl)
end Proc

/-- Redundant signed numerator p - m and positive denominator d+1.
Every component uses a unary string terminated by a zero. -/
abbrev Q := (ℕ × ℕ) × ℕ

namespace Q
def den (x : Q) := x.2+1
def num (x : Q) : ℚ := (x.1.1 : ℚ) - x.1.2
def val (x : Q) := num x / (den x : ℚ)
def ofNat (n : ℕ) : Q := ((n,0),0)
def neg (x : Q) : Q := ((x.1.2,x.1.1),x.2)
def add (x y : Q) : Q :=
  ((x.1.1 * den y + y.1.1 * den x, x.1.2 * den y + y.1.2 * den x),
    (den x * den y).pred)
def mul (x y : Q) : Q :=
  ((x.1.1 * y.1.1 + x.1.2 * y.1.2, x.1.1 * y.1.2 + x.1.2 * y.1.1),
    (den x * den y).pred)
def inv (x : Q) : Q :=
  if x.1.1 < x.1.2 then ((0,den x),(x.1.2-x.1.1).pred)
  else if x.1.1 = x.1.2 then ofNat 0 else ((den x,0),(x.1.1-x.1.2).pred)

theorem pos (x : Q) : 0 < den x := Nat.succ_pos _
theorem nonzero (x : Q) : (den x : ℚ) ≠ 0 := by exact_mod_cast (pos x).ne'
theorem ofNat_val (n : ℕ) : val (ofNat n) = n := by simp [val,ofNat,den,num]
theorem neg_val (x : Q) : val (neg x) = -val x := by simp [val,neg,den,num,← neg_div,neg_sub]

theorem add_val (x y : Q) : val (add x y) = val x + val y := by
  have h : den (add x y) = den x * den y := Nat.succ_pred_eq_of_pos (Nat.mul_pos (pos x) (pos y))
  rw [val,h,val,val,div_add_div _ _ (nonzero x) (nonzero y)]
  simp only [num,add,Nat.cast_add,Nat.cast_mul]
  ring

theorem mul_val (x y : Q) : val (mul x y) = val x * val y := by
  have h : den (mul x y) = den x * den y := Nat.succ_pred_eq_of_pos (Nat.mul_pos (pos x) (pos y))
  rw [val,h,val,val,div_mul_div_comm]
  simp only [num,mul,Nat.cast_add,Nat.cast_mul]
  ring

theorem inv_val (x : Q) : val (inv x) = (val x)⁻¹ := by
  unfold inv
  conv_rhs => rw [val,inv_div]
  split
  next h =>
    have e : (x.1.2 - x.1.1).pred + 1 = x.1.2 - x.1.1 := by rw [Nat.pred_eq_sub_one]; omega
    simp only [val,num,den,e,Nat.cast_sub h.le,Nat.cast_zero,zero_sub]
    rw [neg_div,← div_neg,neg_sub]
  split
  next h => simp [ofNat_val,num,h]
  next h =>
    have e : (x.1.1 - x.1.2).pred + 1 = x.1.1 - x.1.2 := by rw [Nat.pred_eq_sub_one]; omega
    simp only [val,num,den,e,Nat.cast_zero,sub_zero,Nat.cast_sub (show x.1.2 ≤ x.1.1 by omega)]

variable {f g : X → Q}
def p (x : Proc f) := x.thenDo (fst _ _)|>.thenDo (fst _ _)
def m (x : Proc f) := x.thenDo (fst _ _)|>.thenDo (snd _ _)
def d (x : Proc f) := x.thenDo (snd _ _)|>.thenDo inc
def nat {f : X → ℕ} (x : Proc f) : Proc (fun z => ofNat (f z)) :=
  (x.pair (const X 0)).pair (const X 0)
def negative (x : Proc f) : Proc (fun z => neg (f z)) :=
  ((m x).pair (p x)).pair (x.thenDo (snd _ _))
def sum (x : Proc f) (y : Proc g) : Proc (fun z => add (f z) (g z)) :=
  ((((p x).mul (d y)).add ((p y).mul (d x))).pair
    (((m x).mul (d y)).add ((m y).mul (d x)))).pair (((d x).mul (d y)).thenDo pred)
def product (x : Proc f) (y : Proc g) : Proc (fun z => mul (f z) (g z)) :=
  ((((p x).mul (p y)).add ((m x).mul (m y))).pair
    (((p x).mul (m y)).add ((m x).mul (p y)))).pair (((d x).mul (d y)).thenDo pred)
def inverse (x : Proc f) : Proc (fun z => inv (f z)) :=
  (((p x).lt (m x)).cond
    (((const X 0).pair (d x)).pair (((m x).sub (p x)).thenDo pred))
    (((p x).eq (m x)).cond (const X (ofNat 0))
      (((d x).pair (const X 0)).pair (((p x).sub (m x)).thenDo pred)))).change
    (by intro; simp [inv,den])

def below (x : Proc f) (y : Proc g) : Proc (fun z => decide (val (f z) < val (g z))) :=
  (let u := sum x (negative y)
   (p u).lt (m u)).change (by
     intro z
     let a := add (f z) (neg (g z))
     have h : val a < 0 ↔ a.1.1 < a.1.2 := by
       have e : (0 : ℚ) < den a := by exact_mod_cast pos a
       rw [val,div_lt_iff₀ e,zero_mul,num,sub_neg]
       norm_cast
     have k : val a = val (f z) - val (g z) := by unfold a; rw [add_val,neg_val,sub_eq_add_neg]
     rw [k,sub_neg] at h
     exact decide_eq_decide.mpr h.symm)

def equal (x : Proc f) (y : Proc g) : Proc (fun z => decide (val (f z) = val (g z))) :=
  (let u := sum x (negative y)
   (p u).eq (m u)).change (by
     intro z
     let a := add (f z) (neg (g z))
     have h : val a = 0 ↔ a.1.1 = a.1.2 := by
       rw [val,div_eq_zero_iff,or_iff_left (nonzero a),num,sub_eq_zero]; norm_cast
     have k : val a = val (f z) - val (g z) := by unfold a; rw [add_val,neg_val,sub_eq_add_neg]
     rw [k,sub_eq_zero] at h
     exact decide_eq_decide.mpr h.symm)

end Q
end BitComplexity.Wire
