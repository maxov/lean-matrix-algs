import Algorithms.Solvers.Ellipsoid.Theory.Scale
import Computation.Bits.Rational

/-! The iteration exponent is computed in unary from binary radii. -/
namespace MatrixAlgorithms.Ellipsoid.Binary
open Turing.MultiTapeTM
variable {α : Type} {e : α ↪ List Bool} {B r : α → ℚ}

@[fun_prop] theorem scaleBits_polyTime
    (hB : ComputableInPolyTime B e encRat) (hr : ComputableInPolyTime r e encRat) :
    ComputableInPolyTime (fun x => scaleBits (B x) (r x)) e encUnary := by
  polytime [scaleBits]

end MatrixAlgorithms.Ellipsoid.Binary
