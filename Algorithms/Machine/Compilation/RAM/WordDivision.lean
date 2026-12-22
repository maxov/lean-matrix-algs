import Algorithms.Machine.Compilation.Certificate
import Algorithms.Machine.Rational.Transfer

/-! A unary quotient/remainder counter. Increment the quotient
whenever the next remainder reaches the divisor. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

variable {X : Type} [Format X]

abbrev Counter := ℕ × ℕ × ℕ

def tick (x : Counter) : Counter :=
  (x.1, if x.2.2+1 = x.1 then (x.2.1+1,0) else (x.2.1,x.2.2+1))

open Proc in
def tickCode : Proc tick :=
  let d := fst ℕ (ℕ × ℕ)
  let qr := snd ℕ (ℕ × ℕ)
  let q := qr.thenDo (fst _ _)
  let r := qr.thenDo (snd _ _)
  (d.pair (((r.thenDo inc).eq d).cond
    ((q.thenDo inc).pair (const _ 0)) (q.pair (r.thenDo inc)))).change
    (by intro; simp [tick])

theorem tick_eq (n d : ℕ) :
    tick^[n] (d,0,0) = (d,n/d,n%d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,tick]
    by_cases h : d = 0
    · simp [h]
    have lt := Nat.mod_lt n (Nat.pos_of_ne_zero h)
    have eq := Nat.mod_add_div n d
    dsimp only
    split
    next e =>
      obtain ⟨q,r⟩ := (Nat.div_mod_unique (a := n+1) (d := n/d+1) (c := 0)
        (Nat.pos_of_ne_zero h)).mpr (by rw [Nat.mul_succ]; omega)
      rw [q,r]
    next e =>
      obtain ⟨q,r⟩ := (Nat.div_mod_unique (a := n+1) (d := n/d) (c := n%d+1)
        (Nat.pos_of_ne_zero h)).mpr (by omega)
      rw [q,r]

open Proc in
def quotient : Proc (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) :=
  (((fst ℕ ℕ).pair ((snd ℕ ℕ).pair (const _ (0,0)))).thenDo
    (tickCode.iter.thenDo (snd _ _))).change (by intro; simp [tick_eq])

end
end BitComplexity.Wire.RAM
