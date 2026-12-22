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

omit [DecidableEq E] in
theorem transfer_room : TransferRoom G.normalized B (G.hierarchyBase+N) dst limit := by
  intro l A ls fit len z count
  have cap := history_capacity (G := G) (A := A) (extra := sideSpace N+0)
    (i := ls.length+1) fit len
  rw [Nat.succ_mul] at cap
  have cells := layerSpace ls
  have small := G.normalized.induced_size A
  have le : G.normalized.regionSize A ≤ N+2*Fintype.card ↥(live G.cap) :=
    (G.normalized.region_mono (Finset.subset_univ A)).trans G.normalized.records_total.le
  constructor
  · unfold pruneBase splitSpace
    omega
  unfold pruneBase approxSpace splitSpace transferSpace
  omega

def transferGame (r : ℕ) (game writer : Block) := (game.seq (newLayer r writer)).seq closeLayer

local notation "play" => transferGame dst game writer
local notation "trim" => trimWithCut B finish
local notation "width" => G.pruneWidth play trim size

theorem compile_transfers
    (reply : TransferReplies G.normalized G.liveOrder B G.tableStart dir
      width H dst limit (HasCaps G.normalized B) game)
    (write : LayerWriter V width D dst limit writer)
    (cut : TrimPrep G.normalized G.liveOrder B G.tableStart dir
      width F limit (WithTests G.normalized limit width (HasTrimArcs G.normalized B))
      (TrimCut G.normalized B) finish) :
    G.CompiledUsing (G.pruneCode play trim size)
      (pruneRate B (H+(2*D+76)+4) (479+F)) (G.pruneLimit size) :=
  compile_cuts (reply.layers (transfer_room (G := G)) write).replies cut

end GraphAlgorithms.Congestion.Network
