import Algorithms.Graph.FairFlow.CompileSpokes
import Algorithms.Graph.FairFlow.FinishTrim

/-! The final supply and the global mask are part of the compiled
program. The intermediate routine consumes and returns regional arrays. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B (Fintype.card V)

def compactGame (b : ℕ) (game finish : Block) := spokeGame b game (trimGame finish)

theorem compile_trim
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      (G.approxWidth (compactGame B game finish) (G.splitSpace extra)) H
      (G.approxSpace (G.splitSpace extra)) (HasCaps G.solverGraph B) game)
    (trim : CompactTrims G.solverGraph G.solverOrder B G.tableStart dir
      (G.approxWidth (compactGame B game finish) (G.splitSpace extra)) F
      (G.approxSpace (G.splitSpace extra)) (Supplied G.solverGraph) finish) :
    G.Compiled (compactGame B game finish)
      (layerPrice B (splitPrice B+(91+H)+76) (91+(F+8))) (G.splitSpace extra) := by
  refine compile_spokes reply (trim.finish ?_)
  change bound (G.hierarchyBase+Fintype.card V) (Fintype.card V) B+roundRegs.length+
    Fintype.card V ≤ _
  unfold approxSpace splitSpace historySpace sideSpace finishLimit
  omega

end GraphAlgorithms.Congestion.Network
