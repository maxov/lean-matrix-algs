import RealRAM.WireStore

namespace BitComplexity.Wire
open RealRAM
variable {d : ℕ} {E : Type} [Format E]
abbrev Scope (d : ℕ) (E : Type) [Format E] := Fin d → Arrow E ℕ
def env (a : Scope d E) (e : E) : Env d := fun i => (a i).eval e

def number (a : Scope d E) : NatExpr d false → Arrow (E × Store) ℕ
  | .lit n => .pure _ n
  | .index i => (a i).after (.fst _ _)
  | .load b i => loadNat b (number a i)
  | .add x y => .lift ((number a x).proc.add (number a y).proc)
  | .sub x y => .lift ((number a x).proc.sub (number a y).proc)
  | .mul x y => .lift ((number a x).proc.mul (number a y).proc)

def real (a : Scope d E) : ScalarExpr d false → Arrow (E × Store) Q
  | .zero => .pure _ (Q.ofNat 0)
  | .one => .pure _ (Q.ofNat 1)
  | .cast n => .lift (Q.nat (number a n).proc)
  | .load b i => loadQ b (number a i)
  | .add x y => .lift (Q.sum (real a x).proc (real a y).proc)
  | .sub x y => .lift (Q.sum (real a x).proc (Q.negative (real a y).proc))
  | .mul x y => .lift (Q.product (real a x).proc (real a y).proc)
  | .div x y => .lift (Q.product (real a x).proc (Q.inverse (real a y).proc))

def guard (a : Scope d E) : Test d false → Arrow (E × Store) Bool
  | .lt x y => .lift ((number a x).proc.lt (number a y).proc)
  | .eq x y => .lift ((number a x).proc.eq (number a y).proc)
  | .below x y => .lift (Q.below (real a x).proc (real a y).proc)
  | .equal x y => .lift (Q.equal (real a x).proc (real a y).proc)

variable (a : Scope d E) (e : E) (s : Store)

theorem number_eq (n : NatExpr d false) :
    (number a n).eval (e,s) = n.read (env a e) (Rational.header (decode s)) := by
  induction n with
  | lit | index => rfl
  | load b i hi => exact congrArg ((decode s).nat b) hi
  | add x y hx hy => exact congrArg₂ Nat.add hx hy
  | sub x y hx hy => exact congrArg₂ Nat.sub hx hy
  | mul x y hx hy => exact congrArg₂ Nat.mul hx hy
  | quot _ _ h | rem _ _ h => contradiction

theorem real_eq (x : ScalarExpr d false) :
    Q.val ((real a x).eval (e,s)) = Rational.scalar (env a e) (decode s) x := by
  induction x with
  | zero => simpa using! Q.ofNat_val 0
  | one => simpa using! Q.ofNat_val 1
  | cast n => exact (Q.ofNat_val _).trans (congrArg Nat.cast (number_eq a e s n))
  | load b i => exact congrArg ((decode s).scalar b) (number_eq a e s i)
  | add x y hx hy => exact (Q.add_val _ _).trans (congrArg₂ (· + ·) hx hy)
  | sub x y hx hy =>
    change Q.val (Q.add _ (Q.neg _)) = _
    rw [Q.add_val,Q.neg_val,hx,hy,Rational.scalar,sub_eq_add_neg]
  | mul x y hx hy => exact (Q.mul_val _ _).trans (congrArg₂ (· * ·) hx hy)
  | div x y hx hy =>
    change Q.val (Q.mul _ (Q.inv _)) = _
    rw [Q.mul_val,Q.inv_val,hx,hy,Rational.scalar,div_eq_mul_inv]
  | min _ _ h | max _ _ h => contradiction

theorem guard_eq (x : Test d false) :
    (guard a x).eval (e,s) = Rational.test (env a e) (decode s) x := by
  cases x <;> simp only [guard,Arrow.lift,Rational.test,number_eq,real_eq]

end BitComplexity.Wire
