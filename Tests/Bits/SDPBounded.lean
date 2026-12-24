import Algorithms.Solvers.SDP.Binary.Inspect
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Origin decisions, contradictory equations, and independent validation
of externally supplied witnesses for a one-dimensional bounded problem. -/
namespace Tests.Bits.SDPBounded
open MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Equations.Binary Turing.MultiTapeTM

private def task (b R : ℚ) : Task :=
  ((⟨1,1,!![1],![b],[]⟩,[1]),R,1/4,1/8)

#guard inspect (task 0 0) (minimize (task 0 0))
#guard (minimize (task 1 0)).isNone
#guard inspect (task 1 0) none
#guard !(inspect (task 0 1) none)
#guard inspect (task 0 1) (some ([0],0,⟨2,2,[[0,0],[0,0]]⟩))
#guard !(inspect (task 0 1) (some ([1],0,⟨2,2,[[0,0],[0,0]]⟩)))
#guard !(inspect (task 0 1) (some ([0],0,⟨2,2,[[0,1],[0,0]]⟩)))
#guard !(inspect (task 0 1) (some ([0],0,⟨2,2,[[-1,0],[0,0]]⟩)))
#guard (minimize ((⟨2,1,!![1;1],![1,2],[]⟩,[1]),2,1,1)).isNone

example (p : Task) (hr : 0 ≤ p.2.1) (he : 0 < p.2.2.1) (hd : 0 < p.2.2.2) :
    inspect p (minimize p) = true := minimize_checked _ hr he hd

example : ComputableInPolyTime minimize encTask encResult := minimize_polyTime

example : ComputableInPolyTime (fun p : Task × Option Binary.Output => inspect p.1 p.2)
    (encProd encTask encResult) encBool := inspect_polyTime

end Tests.Bits.SDPBounded
