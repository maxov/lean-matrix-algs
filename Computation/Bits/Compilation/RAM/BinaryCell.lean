import Computation.Bits.Compilation.RAM.ReadCell
import Computation.Bits.Compilation.RAM.TestCode
import Computation.Bits.Rational
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-! Binary arithmetic for the Wire simulator. Reduce the redundant
fraction in each cell once, then use binary words and reduced rationals
throughout scalar operations and comparisons. -/
namespace BitComplexity.Wire.RAM.Binary
open Cslib.GenericRAM.Algebraic Turing.MultiTapeTM

abbrev Data := Bool × ℕ × ℚ
abbrev enc := encProd encBool (encProd encNat encRat)
def reduce (x : Cell) : Data := (x.1,x.2.1,Q.val x.2.2)
def value (x : Data) : ℕ ⊕ ℚ := if x.1 then .inr x.2.2 else .inl x.2.1
def word (k : ℕ) : Data := (false,k,0)
def field (q : ℚ) : Data := (true,0,q)

def step (o : Operation) (x y : Data) : Data :=
  match o with
  | .wordAdd => word (x.2.1 + y.2.1)
  | .wordSub => word (x.2.1 - y.2.1)
  | .wordMul => word (x.2.1 * y.2.1)
  | .wordDiv => word (x.2.1 / y.2.1)
  | .wordMod => word (x.2.1 % y.2.1)
  | .add => field (x.2.2 + y.2.2)
  | .sub => field (x.2.2 - y.2.2)
  | .mul => field (x.2.2 * y.2.2)
  | .div => field (x.2.2 / y.2.2)
  | .neg => field (-x.2.2)
  | .toField => field x.2.1

def test (t : Test) (x y : Data) : Bool :=
  match t with
  | .wordEq => decide (x.2.1 = y.2.1)
  | .wordLt => decide (x.2.1 < y.2.1)
  | .eq => decide (x.2.2 = y.2.2)
  | .lt => decide (x.2.2 < y.2.2)

theorem reduce_value (x : Cell) : value (reduce x) = Cell.val x := rfl

theorem reduce_step (o : Operation) (x y : Cell) :
    reduce (scalar o x y) = step o (reduce x) (reduce y) := by
  cases o <;> simp [scalar,step,Cell.word,word,Cell.field,field,reduce,
    Q.ofNat_val,Q.add_val,Q.neg_val,Q.mul_val,Q.inv_val,sub_eq_add_neg,div_eq_mul_inv]

theorem reduce_test (t : Test) (x y : Cell) :
    compare t x y = test t (reduce x) (reduce y) := by cases t <;> rfl

theorem step_value (o : Operation) (x : Fin o.arity → Cell) {v : ℕ ⊕ ℚ}
    (h : evalOp o (Cell.val ∘ x) = some v) :
    value (step o (reduce (x (first o))) (reduce (x (second o)))) = v := by
  rw [← reduce_step,reduce_value]
  exact scalar_eq _ _ h

attribute [local irreducible] encNat encRat

theorem reduce_polyTime :
    ComputableInPolyTime reduce Cell.encBinary enc := by
  polytime [reduce,Q.val,Q.num,Q.den,enc,Cell.encBinary]

theorem step_polyTime (o : Operation) :
    ComputableInPolyTime (fun p : Data × Data => step o p.1 p.2) (encProd enc enc) enc := by
  cases o <;> polytime [enc,step,word,field]

theorem test_polyTime (t : Test) :
    ComputableInPolyTime (fun p : Data × Data => test t p.1 p.2) (encProd enc enc) encBool := by
  cases t <;> polytime [enc,test]

/-- Include parsing and normalizing both legacy cell inputs. The result is
in the reduced encoding, ready to be reused as a binary operand. -/
theorem wire_step_polyTime (o : Operation) :
    ComputableInPolyTime (fun p : Cell × Cell => reduce (scalar o p.1 p.2))
      (encProd Cell.encWire Cell.encWire) enc := by
  have read := reduce_polyTime.comp Cell.ofWire_polyTime
  refine ((step_polyTime o).comp ((read.comp (.fst _ _)).prod (read.comp (.snd _ _)))).of_enc_eq
    fun p => congrArg enc (reduce_step o p.1 p.2)

theorem wire_test_polyTime (t : Test) :
    ComputableInPolyTime (fun p : Cell × Cell => compare t p.1 p.2)
      (encProd Cell.encWire Cell.encWire) encBool := by
  have read := reduce_polyTime.comp Cell.ofWire_polyTime
  refine ((test_polyTime t).comp ((read.comp (.fst _ _)).prod (read.comp (.snd _ _)))).of_enc_eq
    fun p => congrArg encBool (reduce_test t p.1 p.2)

end BitComplexity.Wire.RAM.Binary
