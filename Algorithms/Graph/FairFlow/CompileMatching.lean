import Algorithms.Graph.FairFlow.CompileRegional
import Algorithms.Graph.FairFlow.ExtractMatch

/-! The two kinds of calls share a solver and a workspace.
The only parameter left in this compiler is flow extraction. -/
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

def matchBase (G : Network V E) := G.pruneBase (G.transferSpace 0)-3

omit [DecidableEq E] [DecidableEq V] in
theorem match_space :
    dst+roundRegs.length+3*(N+2*M) = G.matchBase ∧
    G.matchBase+3+proposalSpace N M B+extra = limit := by
  unfold matchBase pruneBase approxSpace splitSpace regionalSpace transferSpace
  omega

local notation "play" => transferGame dst (extractMatch G.matchBase limit B game) COO.Diffusion.run
local notation "post" => trimWithCut B (trimProposal limit B)
local notation "width" => G.pruneWidth play post size

theorem compile_matching
    (extract : Extracts G.solverGraph B G.tableStart dir width H dst G.matchBase limit game) :
    G.CompiledUsing (G.pruneCode play post size)
      (pruneRate B (matchRate B+H+274) (479+trimRate B)) (G.pruneLimit size) := by
  have space := match_space (G := G) (extra := extra)
  apply compile_regional
  exact extract.transfers G.solver_input (split_room (G := G) (extra := 0)) (by omega) (by omega)

end GraphAlgorithms.Congestion.Network
