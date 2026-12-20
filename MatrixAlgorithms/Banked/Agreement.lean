import MatrixAlgorithms.VectorWork
import MatrixAlgorithms.Banked.VectorAdd
import MatrixAlgorithms.Banked.Dot

/-! Frontier certificates for the mathematical functions used by the banked clients.
The input type is shared. Each machine still uses its own encoding and cost model. -/
namespace RealRAM
open Cslib.GenericRAM.Algebraic

theorem Dot.frontier_work : RealComputableInO Dot.dot (· + 1) PairInput.n :=
  MatrixAlgorithms.Vector.dot_work

theorem VectorAdd.frontier_work :
    RealComputableInO (fun a => List.ofFn (VectorAdd.sum a).x) (· + 1) PairInput.n :=
  MatrixAlgorithms.Vector.add_work

end RealRAM
