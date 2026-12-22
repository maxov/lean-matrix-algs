import Algorithms.Graph.FairFlow.CompilePrune
import Algorithms.Graph.FairFlow.TrimArcCall

/-! Use computed capacities at both kinds of fair-cut call. The
second supply computation uses the flags returned by pruning. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B N

def trimWithArcs (b : ℕ) (finish : Block) := resupply.seq ((buildTrimArcs b).seq finish)

local notation "width" => G.pruneWidth game (trimWithArcs B finish) extra

theorem compile_arcs
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      width H (G.pruneBase extra) (Traversal.TableCaps G.solverGraph B (G.pruneBase extra) width) game)
    (trim : CompactTrims G.solverGraph G.solverOrder B G.tableStart dir
      width F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) width (HasTrimArcs G.solverGraph B)) finish) :
    G.CompiledUsing (G.pruneCode game (trimWithArcs B finish) extra)
      (pruneRate B H (410+F)) (G.pruneLimit extra) := by
  have space := prune_space (G := G) extra
  rw [show 410+F = 158+(252+F) by omega]
  apply compile_prune reply
  apply CompactTrims.prependStep (P := WithTests G.solverGraph (G.pruneBase extra) width
    (Pruned G.solverGraph B)) (Q := WithTests G.solverGraph (G.pruneBase extra) width
    (Resupplied G.solverGraph B))
  · apply trim.prependStep
    exact (prepareTrimArcs (by
      change bound (G.hierarchyBase+N) N B+roundRegs.length+3*N ≤ _
      omega)).frame tables_stable
  exact (prepareSurvivors (by
    change bound (G.hierarchyBase+N) N B+roundRegs.length+N+N ≤ _
    omega)).frame tables_stable

end GraphAlgorithms.Congestion.Network
