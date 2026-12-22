import Algorithms.Matrix.Vector.Pointwise

/-!
# Compiling scalar expressions for vector loops

A scalar program consumes two field values. Its instruction count is independent of
the values, including for the two branches of guarded division. The left operand
is the accumulator. The right operand survives every operation.
-/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

/-- A certified implementation of a binary function. -/
structure Scalar (f : ℝ → ℝ → ℝ) where
  code : Block
  cost : ℕ
  correct : Binary code f cost

namespace Scalar
variable {f g : ℝ → ℝ → ℝ}

/-- Substitute a computed value into the left argument, keeping the right one live. -/
def bind (a : Scalar f) (b : Scalar g) : Scalar (fun x y => g (f x y) y) where
  code := .seq a.code b.code
  cost := a.cost + b.cost
  correct := by
    constructor
    · simpa [readOnly] using And.intro a.correct.1 b.correct.1
    intro w d x y hx hy
    obtain ⟨e,first,hz,fr⟩ := a.correct.2 w d x y hx hy
    obtain ⟨t,last,out,fr'⟩ := b.correct.2 w e _ y hz ((fr.reg 9 (by decide)).trans hy)
    exact ⟨t,first.seq last,out,fr.trans fr'⟩

def left : Scalar (fun x _ => x) :=
  ⟨.skip,0,rfl,fun _ s _ _ h _ => ⟨_,.skip,h,Frame.refl s⟩⟩

def right : Scalar (fun _ y => y) :=
  ⟨.op (.copy 8 9),1,binary_one rfl (by
    intro w s x y _ h
    apply Cslib.Program.Exec.op
    change (Op.copy (M := real) (8 : Reg) 9).eval w s = _
    simp [Op.eval,real,model,Data.move,admissible,h])⟩

def add : Scalar (· + ·) :=
  ⟨.op (.alu .add 8 ![8,9]),1,binary_one rfl (fun _ _ _ _ x y => exec_add x y)⟩

def sub : Scalar (· - ·) := ⟨_,_,subtract⟩
def mul : Scalar (· * ·) := ⟨_,_,multiply⟩
def div : Scalar (· / ·) := ⟨_,_,divide⟩
def minimum : Scalar min := ⟨_,_,smaller⟩
def maximum : Scalar max := ⟨_,_,larger⟩

def neg : Scalar (fun x _ => -x) :=
  ⟨.op (.alu .neg 8 ![8]),1,binary_one rfl (fun _ _ _ _ x _ => exec_neg x)⟩

def square : Scalar (fun x _ => x^2) :=
  ⟨.op (.alu .mul 8 ![8,8]),1,binary_one rfl (by
    intro _ _ _ _ x _
    simp only [sq]
    exact exec_mul x x)⟩

/-- Reassociate to avoid a temporary for the square. -/
def mulSquare : Scalar (fun x y => x*y^2) :=
  ⟨(mul.bind mul).code,(mul.bind mul).cost,by simpa only [sq, mul_assoc] using (mul.bind mul).correct⟩

def squared (a : Scalar f) : Scalar (fun x y => f x y ^ 2) := a.bind square
def negative (a : Scalar f) : Scalar (fun x y => -f x y) := a.bind neg
def addRight (a : Scalar f) : Scalar (fun x y => f x y + y) := a.bind add
def subRight (a : Scalar f) : Scalar (fun x y => f x y - y) := a.bind sub
def mulRight (a : Scalar f) : Scalar (fun x y => f x y * y) := a.bind mul
def divRight (a : Scalar f) : Scalar (fun x y => f x y / y) := a.bind div
def minRight (a : Scalar f) : Scalar (fun x y => min (f x y) y) := a.bind minimum
def maxRight (a : Scalar f) : Scalar (fun x y => max (f x y) y) := a.bind maximum
def weight (a : Scalar f) : Scalar (fun x y => f x y * y^2) := a.bind mulSquare

/-- Synthesize a straight-line accumulator expression from its mathematical type.
Every successful application produces a kernel-checked program and cost. -/
macro "compile_scalar" : tactic =>
  `(tactic| repeat' first
    | exact Scalar.left | exact Scalar.right | exact Scalar.square | exact Scalar.neg
    | exact Scalar.add | exact Scalar.sub | exact Scalar.mul | exact Scalar.div
    | exact Scalar.minimum | exact Scalar.maximum | exact Scalar.mulSquare
    | apply Scalar.squared | apply Scalar.negative | apply Scalar.weight
    | apply Scalar.addRight | apply Scalar.subRight | apply Scalar.mulRight
    | apply Scalar.divRight | apply Scalar.minRight | apply Scalar.maxRight)

end Scalar
end
end MatrixAlgorithms
