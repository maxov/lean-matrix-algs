import Algorithms.Matrix.DotProduct.Streaming.Agreement
import Algorithms.Machine.Compilation.RAM.FirstCell

/-! The compiled dot kernel takes the same tagged cells as the
Frontier program, with signed integer values in the field cells. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w b : ℕ}

variable {x y : Fin n → ℤ}

def integer (x : ℤ) : Q := ((x.toNat,(-x).toNat),0)

theorem integer_val (x : ℤ) : Q.val (integer x) = (x : ℚ) := by
  simp [Q.val,Q.num,Q.den,integer]
  exact_mod_cast (show (x.toNat : ℤ) - (-x).toNat = x by omega)

def array (x : Fin n → ℤ) := word n :: List.ofFn (fun i => field (integer (x i)))

def dotInput (x y : Fin n → ℤ) := array x ++ array y

open MatrixAlgorithms in
theorem layout (x y : Fin n → ℤ) :
    (dotInput x y).map val = (Vector.pairEnc ℚ).encode (Bit.input x y) := by
  change _ = RAMLib.Algebraic.Rational.vector.encode (List.ofFn (fun i => (x i : ℚ))) ++
    RAMLib.Algebraic.Rational.vector.encode (List.ofFn (fun i => (y i : ℚ)))
  rw [vectorCells,vectorCells]
  simp [dotInput,array,List.map_ofFn,Function.comp_def,integer_val]

def source : Program M 24 :=
  (MatrixAlgorithms.Vector.dotProgram.program 0).map Rational.lower

def genericDot := program source initCode retrieveCode

end
end BitComplexity.Wire.RAM
