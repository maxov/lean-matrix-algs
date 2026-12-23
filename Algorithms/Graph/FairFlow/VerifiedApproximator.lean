import Algorithms.Graph.FairFlow.CompileForest
import Algorithms.Graph.FairFlow.RunExtraction

/-! A concrete online congestion approximator for arbitrary finite
networks. The original graph supplies the raw input. The compiler
specializes workspace addresses to the dimensions and capacity scale. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal Regional
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : Network V E)
local notation "N" => Fintype.card V
local notation "M" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "scratchSize" => forestSpace V (Subtype (· ∈ live G.cap)) B

def extractionCode : Block :=
  let p := G.matchBase
  let o := p+3+proposalSpace N M B
  let q := G.pruneLimit (G.regionalSpace scratchSize)
  useWorkspace (extractFlow V (Subtype (· ∈ live G.cap)) B p o q (G.pruneBase 0+roundRegs.length))

def approximatorCode := G.forestCode G.extractionCode scratchSize

def approximatorLimit := G.forestLimit scratchSize

def approximatorRate (b : ℕ) := forestPrice b (extractionRate b)

/-- A live caller may use a larger address space than the standalone
compiler, for example to keep other inputs above the forest. -/
theorem approximator_rows {w : ℕ} (room : G.approximatorLimit < 2^w) :
    BuildRows G.solverGraph G.solverOrder B G.tableStart (directory G.tableStart B N) w
      (approximatorRate B) G.approximatorLimit G.approximatorCode := by
  have space := match_space (G := G) (extra := scratchSize)
  apply forest_rows (G := G) (extra := scratchSize) (game := G.extractionCode)
    (H := extractionRate B) room
  exact runExtraction G.solver_input space.1.le le_rfl space.2.le room

/-- No solver, mask implementation or regional price is assumed. The
error bound counts faults, deadline misses and incorrect outputs together. -/
theorem verified_approximator :
    G.CompiledUsing G.approximatorCode (approximatorRate B) G.approximatorLimit := by
  exact compile_using forest_limit G.approximator_rows

end GraphAlgorithms.Congestion.Network
