import Algorithms.Solvers.SDP.Binary.Affine
import Algorithms.Solvers.SDP.Binary.Box
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Equation-constrained SDP, including a bound on an eliminated coordinate. -/
namespace Tests.Bits.SDPEquations
open MatrixAlgorithms MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Equations
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM

private def A := (!![1,-3] : Matrix (Fin 1) (Fin 2) ℚ)
private def b : Fin 1 → ℚ := ![2]
private def L : System 2 := boxed [] 3
private def f : Form 2 := (1,![2,-1])
private def M := RowTable.ofMatrix A

-- x₀ = 2 + 3 x₁, so 1 + 2 x₀ - x₁ = 5 + 5 x₁.
#guard (form A b f).1 == 5
#guard List.ofFn (form A b f).2 == [5]
#guard Equations.Binary.form (Rational.Equations.Binary.N M)
    (Rational.Equations.Binary.offset M [2]) (1,[2,-1]) == (5,[5])

-- The remaining coordinate is inside the box, but the first coordinate is 5.
#guard (SDP.Binary.oracle (SDP.Binary.blocks (system A b L)) [0]).isNone
#guard (SDP.Binary.oracle (SDP.Binary.blocks (system A b L)) [1]).isSome
#guard (SDP.Binary.oracle (Equations.Binary.system M [2] (Equations.Binary.boxed 2 [] 3)) [1]).isSome

#guard (Equations.find A b L 3 1).map List.ofFn == some [2,0]
#guard (Equations.find !![2] ![1] (boxed [] 1) 1 (1/4)).map List.ofFn == some [1/2]
#guard (Equations.find !![1;1] ![1,2] [] 1 1).isNone

example : ComputableInPolyTime
    (fun x : Equations.Binary.Instance × ℚ × ℚ =>
      (Equations.find x.1.matrix x.1.rhs x.1.inequalities x.2.1 x.2.2).map List.ofFn)
    (encProd Equations.Binary.encInstance (encProd encRat encRat))
    (encSilentOption (encList encRat)) := Equations.Binary.encoded_find_polyTime

end Tests.Bits.SDPEquations
