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

theorem arc_trims {w : ℕ}
    (trim : CompactTrims G.solverGraph G.solverOrder B G.tableStart dir
      w F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) w (HasTrimArcs G.solverGraph B)) finish) :
    CompactTrims G.solverGraph G.solverOrder B G.tableStart dir w (410+F) (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) w (Pruned G.solverGraph B))
      (trimWithArcs B finish) := by
  have space := prune_space (G := G) extra
  rw [show 410+F = 158+(252+F) by omega]
  apply CompactTrims.prependStep (P := WithTests G.solverGraph (G.pruneBase extra) w
    (Pruned G.solverGraph B)) (Q := WithTests G.solverGraph (G.pruneBase extra) w
    (Resupplied G.solverGraph B))
  · apply trim.prependStep
    exact (prepareTrimArcs (by
      change bound (G.hierarchyBase+N) N B+roundRegs.length+3*N ≤ _
      omega)).frame tables_stable
  exact (prepareSurvivors (by
    change bound (G.hierarchyBase+N) N B+roundRegs.length+N+N ≤ _
    omega)).frame tables_stable

theorem compile_arcs
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      width H (G.pruneBase extra) (Traversal.TableCaps G.solverGraph B (G.pruneBase extra) width) game)
    (trim : CompactTrims G.solverGraph G.solverOrder B G.tableStart dir
      width F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) width (HasTrimArcs G.solverGraph B)) finish) :
    G.CompiledUsing (G.pruneCode game (trimWithArcs B finish) extra)
      (pruneRate B H (410+F)) (G.pruneLimit extra) :=
  compile_prune reply (arc_trims trim)

end GraphAlgorithms.Congestion.Network
