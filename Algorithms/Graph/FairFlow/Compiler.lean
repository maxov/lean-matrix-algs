import Algorithms.Graph.FairFlow.Pipeline

/-! Compile the hierarchy builder before knowing the capacities or
endpoints. Only the retained edge indices and the scale select code.
For positive inputs the retained set is always the entire edge type. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network

namespace Compiler
open MatrixAlgorithms Traversal Regional
variable (V : Type) [Fintype V] {E : Type} [Fintype E] (edges : Finset E) (b : ℕ)
local notation "N" => Fintype.card V
local notation "M" => Fintype.card (Subtype (· ∈ edges))

def table := signBase (Fintype.card E) (Fintype.card ↥edges)
def rows := rowsAt (table edges) b N M
def history := 11+N+gameRounds b (confidence b b)*(12*(N+2*M)+3)
def arena (extra : ℕ) :=
  finishLimit (rows V edges b) N b + (history V edges b+(sideSpace N+extra))
def transfer (extra : ℕ) := roundRegs.length+3*(N+2*M)+3+extra
def matching := arena V edges b (transfer V edges 0)-3
def proposal := proposalSpace N M b
def region := transfer V edges (proposal V edges b+forestSpace V ↥edges b)
def prune := arena V edges b (region V edges b)
def limit := testLimit (prune V edges b) b N
def storage := limit V edges b + (initialLayout V ↥edges).scratch
def reserved := max (storage V edges b) (3+table edges+signCount b N)

def extraction : Block :=
  let p := matching V edges b
  let o := p+3+proposal V edges b
  useWorkspace (extractFlow V ↥edges b p o (limit V edges b) (arena V edges b 0+roundRegs.length))

def builder :=
  let r := prune V edges b
  let game := extractMatch (matching V edges b) r b (extraction V edges b)
  let play := transferGame (arena V edges b 0) game COO.Diffusion.run
  let post := trimWithCut b (trimProposal r b)
  withForest V ↥edges r b (spokeGame b play (pruneFinish b r post))

end Compiler

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
theorem compiler_rows : Compiler.rows V (live G.cap) G.autoBits = G.hierarchyBase := rfl
theorem compiler_storage : Compiler.reserved V (live G.cap) G.autoBits = G.reserved := rfl
theorem compiler_builder : Compiler.builder V (live G.cap) G.autoBits = G.approximatorCode := rfl

omit [Fintype V] in
theorem live_all (positive : ∀ e, 0 < G.cap e) : live G.cap = Finset.univ := by
  ext i
  simp [live,(positive i).ne']

end GraphAlgorithms.Congestion.Network
