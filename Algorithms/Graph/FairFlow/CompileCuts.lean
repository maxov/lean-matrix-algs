import Algorithms.Graph.FairFlow.CompileArcs
import Algorithms.Graph.FairFlow.ReturnTrim

/-! The post-pruning solver returns only its compact cut. The compiler
combines it with the pruned region before resuming the traversal. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B N

def trimWithCut (b : ℕ) (finish : Block) := trimWithArcs b (.seq finish returnTrim)

local notation "width" => G.pruneWidth game (trimWithCut B finish) extra

theorem cut_trims {w : ℕ}
    (cut : TrimPrep G.solverGraph G.solverOrder B G.tableStart dir
      w F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) w (HasTrimArcs G.solverGraph B))
      (TrimCut G.solverGraph B) finish) :
    CompactTrims G.solverGraph G.solverOrder B G.tableStart dir w (479+F) (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) w (Pruned G.solverGraph B))
      (trimWithCut B finish) := by
  have space := prune_space (G := G) extra
  rw [show 479+F = 410+(F+69) by omega]
  refine arc_trims (G := G) (extra := extra) (CompactTrims.prependStep (returnTrim_spec ?_) cut)
  change bound (G.hierarchyBase+N) N B+roundRegs.length+N ≤ _
  omega

theorem compile_cuts
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      width H (G.pruneBase extra) (Traversal.TableCaps G.solverGraph B (G.pruneBase extra) width) game)
    (cut : TrimPrep G.solverGraph G.solverOrder B G.tableStart dir
      width F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) width (HasTrimArcs G.solverGraph B))
      (TrimCut G.solverGraph B) finish) :
    G.CompiledUsing (G.pruneCode game (trimWithCut B finish) extra)
      (pruneRate B H (479+F)) (G.pruneLimit extra) :=
  compile_prune reply (cut_trims cut)

end GraphAlgorithms.Congestion.Network
