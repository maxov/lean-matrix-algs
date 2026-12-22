import Algorithms.Matrix.Vector.Reduction

/-! Electrical energy with supplied resistances. The edge flow may be
signed, and a zero resistance contributes zero without a reciprocal. -/
namespace GraphAlgorithms
open MatrixAlgorithms MatrixAlgorithms.Vector MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

def flowEnergy (a : PairInput) := weightedSquares a

def loss : Block := weightedSquare.code

theorem loss_spec : Binary loss (fun r v => r*v^2) 2 := weightedSquare.correct

theorem flowEnergy_time : Realizes (reducePair loss) (entry pairEnc) (slice 0 encReal)
    flowEnergy (fun a => 10*a.n+10) (Frame Set.univ {0}) :=
  weightedSquare.sum_time

theorem flowEnergy_work : RealComputableInO flowEnergy (· + 1) PairInput.n :=
  weightedSquares_work

end
end GraphAlgorithms
