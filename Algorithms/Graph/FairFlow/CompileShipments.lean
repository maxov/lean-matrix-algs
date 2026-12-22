import Algorithms.Graph.FairFlow.CompileTransfers
import Algorithms.Graph.FairFlow.WriteLayer

/-! The two remaining local routines supply the trimming cut and
the matching cut with its extracted shipments. All changes to the
active set and projection history use the shared matrix kernels. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B N
local notation "size" => G.transferSpace extra
local notation "dst" => G.pruneBase 0
local notation "limit" => G.pruneBase size
local notation "play" => transferGame dst game COO.Diffusion.run
local notation "trim" => trimWithCut B finish
local notation "width" => G.pruneWidth play trim size

theorem compile_shipments
    (reply : TransferReplies G.solverGraph G.solverOrder B G.tableStart dir
      width H dst limit (Traversal.TableCaps G.solverGraph B limit width) game)
    (cut : TrimPrep G.solverGraph G.solverOrder B G.tableStart dir
      width F limit (WithTests G.solverGraph limit width (HasTrimArcs G.solverGraph B))
      (TrimCut G.solverGraph B) finish) :
    G.CompiledUsing (G.pruneCode play trim size)
      (pruneRate B (H+274) (479+F)) (G.pruneLimit size) := by
  exact compile_transfers (G := G) (game := game) (finish := finish) (extra := extra)
    (writer := COO.Diffusion.run) (D := 97) (H := H) (F := F) reply
    (layerWriter (V := V) width dst limit) cut

end GraphAlgorithms.Congestion.Network
