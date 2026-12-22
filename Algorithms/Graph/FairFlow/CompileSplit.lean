import Algorithms.Graph.FairFlow.SplitReply
import Algorithms.Graph.FairFlow.CompileGame

/-! Include the active split in each non-stopped round. One shared
scratch area suffices for every region and every game round. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B (Fintype.card V)

def splitSpace (G : Network V E) (extra : ℕ) :=
  G.historySpace+(sideSpace (Fintype.card V)+extra)

def splitGame (game finish : Block) := regionalGame (.seq chooseSide game) finish

theorem split_room : SideRoom G.solverGraph B (G.hierarchyBase+N)
    (G.approxSpace (G.splitSpace extra)) := by
  intro l A ls fit len
  have room := history_room (G := G) (extra := sideSpace N+extra) (ls := ls) fit len
  apply le_trans _ room
  have := card_le_univ A
  unfold sideSpace
  omega

theorem compile_split
    (reply : SplitReplies G.solverGraph G.solverOrder B G.tableStart dir
      (G.approxWidth (splitGame game finish) (G.splitSpace extra)) H
      (G.approxSpace (G.splitSpace extra)) game)
    (trim : Trims G.solverGraph G.solverOrder B G.tableStart dir
      (G.approxWidth (splitGame game finish) (G.splitSpace extra)) F
      (G.approxSpace (G.splitSpace extra))
      (represented G.solverGraph (G.approxSpace (G.splitSpace extra))) finish) :
    G.Compiled (splitGame game finish) (layerPrice B (splitPrice B+H+76) F)
      (G.splitSpace extra) := by
  exact compile_game (reply.live (fun _ _ _ _ _ => trivial) G.solver_input (split_room (G := G))) trim

end GraphAlgorithms.Congestion.Network
