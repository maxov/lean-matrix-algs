import Algorithms.Graph.FairFlow.CompileShipments
import Algorithms.Graph.FairFlow.TrimProposal

/-! The verified trimming implementation supplies the complete
post-pruning step. The remaining matching reply returns the new
cut and its extracted shipments. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal Regional
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game : Block} {H extra : ℕ}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B N

def regionalSpace (G : Network V E) (extra : ℕ) :=
  G.transferSpace (proposalSpace (Fintype.card V) (Fintype.card (Subtype (· ∈ live G.cap))) G.autoBits+extra)

local notation "size" => G.regionalSpace extra
local notation "dst" => G.pruneBase 0
local notation "limit" => G.pruneBase size
local notation "play" => transferGame dst game COO.Diffusion.run
local notation "post" => trimProposal limit B
local notation "trim" => trimWithCut B post
local notation "width" => G.pruneWidth play trim size

omit [DecidableEq E] [DecidableEq V] in
theorem regional_space :
    bound (G.hierarchyBase+N) N B+roundRegs.length+4*N+3+proposalSpace N M B ≤ limit := by
  have le := prune_space (G := G) 0
  unfold pruneBase approxSpace splitSpace regionalSpace transferSpace at *
  omega

theorem compile_regional
    (reply : TransferReplies G.solverGraph G.solverOrder B G.tableStart dir
      width H dst limit (Traversal.TableCaps G.solverGraph B limit width) game) :
    G.CompiledUsing (G.pruneCode play trim size)
      (pruneRate B (H+274) (479+trimRate B)) (G.pruneLimit size) := by
  exact compile_shipments (extra := proposalSpace N M B+extra) (finish := post)
    reply (trimProposal_spec G.solver_input (regional_space (G := G)))

end GraphAlgorithms.Congestion.Network
