import Algorithms.Machine.Compilation.RAM.Cells

/-! All arithmetic operations of the rational algebraic RAM. The
second argument is ignored by negation and word conversion. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

def scalar (o : Operation) (x y : Cell) : Cell :=
  match o with
  | .wordAdd => word (x.2.1 + y.2.1)
  | .wordSub => word (x.2.1 - y.2.1)
  | .wordMul => word (x.2.1 * y.2.1)
  | .wordDiv => word (x.2.1 / y.2.1)
  | .wordMod => word (x.2.1 % y.2.1)
  | .add => field (Q.add x.2.2 y.2.2)
  | .sub => field (Q.add x.2.2 (Q.neg y.2.2))
  | .mul => field (Q.mul x.2.2 y.2.2)
  | .div => field (Q.mul x.2.2 (Q.inv y.2.2))
  | .neg => field (Q.neg x.2.2)
  | .toField => field (Q.ofNat x.2.1)

open Proc in
def scalarCode {X : Type} [Format X] {f g : X → Cell}
    (x : Proc f) (y : Proc g) (o : Operation) :
    Proc (fun z => scalar o (f z) (g z)) :=
  match o with
  | .wordAdd => setN ((getN x).add (getN y))
  | .wordSub => setN ((getN x).sub (getN y))
  | .wordMul => setN ((getN x).mul (getN y))
  | .wordDiv => setN (((getN x).pair (getN y)).thenDo quotient |>.thenDo (fst _ _))
  | .wordMod => setN (((getN x).pair (getN y)).thenDo quotient |>.thenDo (snd _ _))
  | .add => setQ (Q.sum (getQ x) (getQ y))
  | .sub => setQ (Q.sum (getQ x) (Q.negative (getQ y)))
  | .mul => setQ (Q.product (getQ x) (getQ y))
  | .div => setQ (Q.product (getQ x) (Q.inverse (getQ y)))
  | .neg => setQ (Q.negative (getQ x))
  | .toField => setQ (Q.nat (getN x))

def first (o : Operation) : Fin o.arity := ⟨0,by cases o <;> decide⟩
def second (o : Operation) : Fin o.arity :=
  ⟨1 % o.arity, Nat.mod_lt _ (by cases o <;> decide)⟩

end
end BitComplexity.Wire.RAM
