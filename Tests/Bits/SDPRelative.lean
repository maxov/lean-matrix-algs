import Algorithms.Solvers.SDP.Binary.Relative
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Singular blocks and a singleton affine space. Relative interior
allows this instance even though there is no strict matrix inequality. -/
namespace Tests.Bits.SDPRelative
open MatrixAlgorithms MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Equations
open Turing.MultiTapeTM

private def A := (!![2;4] : Matrix (Fin 2) (Fin 1) ℚ)
private def b : Fin 2 → ℚ := ![1,2]
private def L : System 1 := [⟨1,0,fun _ => 0,rfl,fun _ => rfl⟩]

#guard (Equations.maximize A b L ![3/2] 1 1 (1/32)).map List.ofFn == some [1/2]
#guard (Equations.maximize A ![1,3] L ![3/2] 1 1 (1/32)).isNone

example : RelativeInner A b L 1 ![1/2] := by
  constructor
  · ext i
    fin_cases i <;> norm_num [A,b,Ellipsoid.embed,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · intro x _ _
    simp [L,System.Feasible,Pencil.Feasible,Pencil.value,Matrix.PosSemidef.zero]

example : Ellipsoid.Binary.OraclePolyTime
    (d := fun x : Equations.Binary.Instance × ℚ × ℚ × ℚ => x.1.d)
    (fun x c => Equations.maximize x.1.matrix x.1.rhs x.1.inequalities c x.2.1 x.2.2.1 x.2.2.2)
    (encProd Equations.Binary.encInstance (encProd encRat (encProd encRat encRat))) :=
  Equations.Binary.encoded_maximize_polyTime

end Tests.Bits.SDPRelative
