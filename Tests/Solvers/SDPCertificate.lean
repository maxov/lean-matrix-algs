import Algorithms.Solvers.Ellipsoid.Theory.Optimize
import Algorithms.Solvers.SDP.Theory.Check

/-! Check proposed witnesses independently of the search. -/
namespace Tests.Solvers.SDPCertificate
open MatrixAlgorithms.SDP MatrixAlgorithms.Ellipsoid Matrix

private def scalar (b a : ℚ) : Pencil 1 1 :=
  ⟨!![b],fun _ => !![a],by ext i j; fin_cases i; fin_cases j; rfl,
    fun _ => by ext i j; fin_cases i; fin_cases j; rfl⟩

#guard (scalar (-1) 0).reject ![0] 1 !![1]
#guard !(scalar (-1) 0).reject ![0] 1 !![-1]
#guard !(scalar 0 1).reject ![0] 1 !![1]
#guard (scalar 0 1).checkGap ![1] 1 0 ![0] !![1]
#guard !(scalar 0 1).checkGap ![1] 1 0 ![1] !![1]
#guard !(scalar 0 1).checkGap ![1] 1 0 ![-1] !![1]
#guard !(scalar 0 1).checkGap ![1] 1 2 ![2] !![1]
#guard !checkPSD !![1,1;0,1]

example : ∀ z, InBox 1 z → ¬(scalar (-1) 0).Feasible z :=
  Pencil.reject_sound (c := ![0]) (Y := !![1]) (R := 1) (by decide +kernel)

/-- Exercise enough successive updates to expose accidental recomputation
of the full history behind every entry of a functional matrix. -/
private def corr : Pencil 1 2 :=
  ⟨!![1,0;0,1],fun _ => !![0,1;1,0],by decide,fun _ => by decide⟩

#guard (optimize corr.oracle ![1] 1 256).any fun x =>
  corr.checkGap ![-1] 1 (1/4) x !![1/2,-1/2;-1/2,1/2]

end Tests.Solvers.SDPCertificate
