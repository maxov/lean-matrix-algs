import Algorithms.Graph.FairFlow.Parameters.Extraction
import Algorithms.Graph.FairFlow.Parameters.Header

/-! A fixed hierarchy builder. The measured scale supplies the
parameters for both the matching and trimming calls in every region. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Compiler
open MatrixAlgorithms RAMLib RAMLib.Parameters RAMLib.Algebraic Traversal Regional
variable {α : Type} {l : ℕ} {C : Context α l} {n m b : α → ℕ}
local notation "V" => (fun x => Fin (n x))
local notation "U" => (fun x => (Finset.univ : Finset (Fin (m x))))
variable {p r : α → ℕ}

theorem fromTables_code {game : α → CPU 24} (hr : Word C r)
    (h : Template C game) : Template C (fun x => fromTables (r x) (game x)) := by
  unfold fromTables Algebraic.play preparedLevel level controller Stack.visit Traversal.prepare
    decideRegion tableLevel saveHeader Record.withSaved buildTables copyTests startCopy
  parameter_code
  parameter_arith

theorem match_code (hp : Word C p) (hr : Word C r) (hb : Word C b) :
    Template C (fun x => solveMatch (p x) (r x) (b x)) := by
  have factor : Parameters.Field C (fun x => 1+roundTolerance (b x)) := by
    unfold roundTolerance gameRounds confidence
    parameter_arith
  have call := adjacency_code false hr hb factor
  unfold solveMatch openMatch
  parameter_code

theorem cap_code (hb : Word C b) : Template C (fun x => writeCaps (b x)) := by
  have tol : Parameters.Field C (fun x => roundTolerance (b x)) := by
    unfold roundTolerance gameRounds confidence
    parameter_arith
  have phi : Parameters.Field C (fun x => roundConductance (b x)) := by
    unfold roundConductance depth
    parameter_arith
  simp only [writeCaps,useWorkspace,Record.withSaved,spokeBlock,storeSpokes,spokeForms,
    Kernel.WeightedAffine.rows,Kernel.WeightedAffine.write]
  parameter_code <;> parameter_arith

theorem trim_code (hr : Word C r) (hb : Word C b) :
    Template C (fun x => pruneFinish (b x) (r x) (trimWithCut (b x) (trimProposal (r x) (b x)))) := by
  have call := adjacency_code true hr hb (.const (3/2))
  have phi : Parameters.Field C (fun x => roundConductance (b x)) := by
    unfold roundConductance depth
    parameter_arith
  simp only [pruneFinish,trimWithCut,trimWithArcs,trimGame,buildTrimArcs,trimSpokesBlock,
    Kernel.addNext,Kernel.scaleRow,trimProposal,trimWorkspace,useWorkspace,Record.withSaved,
    solveTrim,runPrune,openPrune,pruneRatio,depth]
  parameter_code <;> parameter_arith

theorem Params.builder_code (a : Params C n m b) :
    Template C (fun x => builder (V x) (U x) (b x)) := by
  have extraction := a.extraction_code
  have matchCall := match_code a.matching_word a.prune_word a.scale
  have post := trim_code a.prune_word a.scale
  have caps := cap_code a.scale
  have base := a.arena_word (.const 0)
  simp only [builder,withForest]
  refine .seq (a.reserve a.limit_word) (fromTables_code a.prune_word ?_)
  unfold spokeGame splitGame regionalGame withLayers playGame playRound guardReply transferGame extractMatch
    matchProposal newLayer useWorkspace Record.withSaved
  parameter_code

end GraphAlgorithms.Congestion.Network.Compiler
