import Algorithms.Graph.FairFlow.CompileCuts
import Algorithms.Graph.FairFlow.TransferReplies

/-! Reserve a single transfer buffer beyond the history and sort
workspace. Its size depends only on the compact graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish writer : Block} {H F D extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B N

def transferSpace (G : Network V E) (extra : ℕ) :=
  roundRegs.length+3*(Fintype.card V+2*Fintype.card ↥(live G.cap))+3+extra

local notation "size" => G.transferSpace extra
local notation "dst" => G.pruneBase 0
local notation "limit" => G.pruneBase size

theorem transfer_room : TransferRoom G.solverGraph B (G.hierarchyBase+N) dst limit := by
  intro l A ls fit len z count
  have cap := history_capacity (G := G) (A := A) (extra := sideSpace N+0)
    (i := ls.length+1) fit len
  rw [Nat.succ_mul] at cap
  have cells := layerSpace ls
  have small := G.solverGraph.induced_size A
  have le : G.solverGraph.regionSize A ≤ N+2*Fintype.card ↥(live G.cap) :=
    (G.solverGraph.region_mono (Finset.subset_univ A)).trans G.solverGraph.records_total.le
  constructor
  · unfold pruneBase splitSpace
    omega
  unfold pruneBase approxSpace splitSpace transferSpace
  omega

def transferGame (r : ℕ) (game writer : Block) := (game.seq (newLayer r writer)).seq closeLayer

local notation "play" => transferGame dst game writer
local notation "trim" => trimWithCut B finish
local notation "width" => G.pruneWidth play trim size

/-- Record a solver reply as one sparse update. The factor of two
bounds the vertices plus transfers in units of the regional charge.
Closing the layer commits its new history cursor. -/
theorem record_transfers {w : ℕ} {P : MatchMemory V}
    (reply : TransferReplies G.solverGraph G.solverOrder B G.tableStart dir
      w H dst limit P game)
    (write : LayerWriter V w D dst limit writer) :
    MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      w (H+(2*D+76)+4) limit P play :=
  (reply.layers (transfer_room (G := G)) write).replies

theorem compile_transfers
    (reply : TransferReplies G.solverGraph G.solverOrder B G.tableStart dir
      width H dst limit (Traversal.TableCaps G.solverGraph B limit width) game)
    (write : LayerWriter V width D dst limit writer)
    (cut : TrimPrep G.solverGraph G.solverOrder B G.tableStart dir
      width F limit (WithTests G.solverGraph limit width (HasTrimArcs G.solverGraph B))
      (TrimCut G.solverGraph B) finish) :
    G.CompiledUsing (G.pruneCode play trim size)
      (pruneRate B (H+(2*D+76)+4) (479+F)) (G.pruneLimit size) :=
  compile_cuts (record_transfers reply write) cut

end GraphAlgorithms.Congestion.Network
