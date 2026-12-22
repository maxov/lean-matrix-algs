import Algorithms.Graph.FairFlow.CompileMatching
import Algorithms.Graph.FairFlow.ForestTables

/-! Compile the online solver with the forest initialized once before
the first level. Extraction can borrow it in every matching round. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal Regional
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game : Block} {H extra : ℕ}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B N
local notation "size" => G.regionalSpace extra
local notation "dst" => G.pruneBase 0
local notation "limit" => G.pruneBase size

def forestLimit (G : Network V E) (extra : ℕ) :=
  G.pruneLimit (G.regionalSpace extra)+(initialLayout V ↥(live G.cap)).scratch

def forestCode (G : Network V E) (game : Block) (extra : ℕ) :=
  let r := G.pruneBase (G.regionalSpace extra)
  let b := G.autoBits
  let play := transferGame (G.pruneBase 0) (extractMatch G.matchBase r b game) COO.Diffusion.run
  let post := trimWithCut b (trimProposal r b)
  withForest V ↥(live G.cap) r b (spokeGame b play (pruneFinish b r post))

def forestWidth (G : Network V E) (game : Block) (extra : ℕ) :=
  G.widthUsing (G.forestCode game extra) (G.forestLimit extra)

def forestPrice (b H : ℕ) :=
  pruneRate b (matchRate b+H+274) (479+trimRate b)+installRate b

local notation "width" => G.forestWidth game extra

theorem compile_forest
    (extract : Extracts G.solverGraph B G.tableStart dir width H dst G.matchBase limit game
      (ForestTables G.solverGraph limit B width)) :
    G.CompiledUsing (G.forestCode game extra) (forestPrice B H) (G.forestLimit extra) := by
  have space := match_space (G := G) (extra := extra)
  have bound' := prune_space (G := G) size
  apply compile_using (by
    unfold forestLimit pruneLimit testLimit pruneBase approxSpace
    omega)
  intro room
  have stable : StableAbove (ForestTables G.solverGraph limit B width) limit := forest_stable room
  have transfers := extract.transfersWith stable (fun _ _ h => h.1) G.solver_input
    (split_room (G := G) (extra := 0)) (by omega) (by omega)
  have reply := (transfers.layers
    (transfer_room (G := G) (extra := proposalSpace N M B+extra))
    (layerWriter (V := V) width dst limit)).replies
  have trim := cut_trims (G := G) (w := width) (extra := size)
    (trimProposal_spec G.solver_input (regional_space (G := G)))
  have mask := prune_mask (G := G) (extra := size) stable (fun _ _ h => h.1) reply trim
  have sizes : 3 ≤ roundRegs.length := by decide
  exact mask.forest G.solver_input (by
    change bound (G.hierarchyBase+N) N B+3 ≤ _
    omega) room

end GraphAlgorithms.Congestion.Network
