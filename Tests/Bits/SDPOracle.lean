import Algorithms.Solvers.SDP.Binary.Oracle
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Executable separation on mixed block orders, and a solver using the
wire encoding alone for dimension and oracle access. -/
namespace Tests.Bits.SDPOracle
open MatrixAlgorithms MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Binary
open Turing.MultiTapeTM Cslib

private def family : System 1 :=
  [⟨0,0,fun _ => 0,rfl,fun _ => rfl⟩,
   ⟨1,!![1],fun _ => !![-2],by decide,fun _ => by decide⟩,
   ⟨2,!![1,0;0,1],fun _ => !![0,1;1,0],by decide,fun _ => by decide⟩]

#guard (oracle [] []).isNone
#guard (oracle (blocks family) [-1]).isNone
#guard (oracle (blocks family) [1/2]).isNone
-- Both nonempty blocks fail. The first cut is the scalar constraint.
#guard oracle (blocks family) [2] == some [2]
-- Only the second nonempty block fails.
#guard oracle (blocks family) [-2] == some [-4]

example : ComputableInPolyTime
    (fun p : Input =>
      (Ellipsoid.solve (System.oracle p.2) 2 (Ellipsoid.iterations p.1 4)).map List.ofFn)
    enc (encSilentOption (encList encRat)) :=
  Ellipsoid.Binary.solve_iterations_polyTime dim_polyTime (.const _) (.const _)
    encoded_oracle_polyTime

end Tests.Bits.SDPOracle
