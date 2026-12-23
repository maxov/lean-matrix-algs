import Algorithms.Graph.FairFlow.Compiler
import Computation.Storage.Exchange.Size

/-! The hierarchy builder changes literals and workspace addresses
with the scale. Its instructions use runtime loops for graph data. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Compiler
open RAMLib RAMLib.Registers RAMLib.Algebraic MatrixAlgorithms Traversal Regional
variable (n m b : ℕ)

theorem forestCall_size (p q k : ℕ) :
    (Extractor.forestCall forestRegs p q k).size = (Extractor.forestCall forestRegs 0 0 0).size :=
  Exchange.call_size_eq ..

theorem scan_size (p o : ℕ) (a : ℚ) :
    (scanMatch (Fin n) (↥(Finset.univ : Finset (Fin m))) p o a).size =
      (scanMatch (Fin 0) (↥(Finset.univ : Finset (Fin 0))) 0 0 0).size := by rfl

theorem seal_fixed {V E : Type} (l : Extractor.LayoutData V E) (p : ℕ) :
    (Extractor.sealInput p l b).size = (Extractor.sealInput 0 (initialLayout (Fin 0) (Fin 0)) 0).size := by rfl

theorem extraction_size :
    (extraction (Fin n) (Finset.univ : Finset (Fin m)) b).size =
    (extraction (Fin 0) (Finset.univ : Finset (Fin 0)) 0).size := by
  simp only [extraction,useWorkspace,Record.withSaved,extractFlow,finishForest,useForest,
    forestCall_size,scan_size,bootForest,readForest,
    COO.Stream.fromAddresses_size,seal_fixed,Cslib.Program.Code.size]

def tableSize := (fromTables 0 .skip).size

theorem tables_size (r : ℕ) (game : Block) :
    (fromTables r game).size = tableSize + game.size := by
  unfold tableSize
  simp only [fromTables,play,preparedLevel,level,controller,Stack.visit,Traversal.prepare,decideRegion,
    Registers.size,Cslib.Program.Code.size]
  have eq : (tableLevel r).size = (tableLevel 0).size := by rfl
  rw [eq]
  omega

theorem writeCaps_size : (writeCaps b).size = (writeCaps 0).size := by rfl

theorem setup_size (a : ℚ) : (Regional.setup b a).size = (Regional.setup 0 0).size := by rfl

theorem solveMatch_size : (solveMatch n m b).size = (solveMatch 0 0 0).size := by
  simp only [solveMatch,fromAdjacency,fromStream,fromArcs,fromPayload,positionTables,setup_size,
    Registers.size,Cslib.Program.Code.size]
  rfl

theorem newLayer_size : (newLayer n COO.Diffusion.run).size = (newLayer 0 COO.Diffusion.run).size := by rfl

theorem runPrune_size : (runPrune b n).size = (runPrune 0 0).size := by rfl

theorem buildTrimArcs_size : (buildTrimArcs b).size = (buildTrimArcs 0).size := by rfl

theorem solveTrim_size : (solveTrim n b).size = (solveTrim 0 0).size := by
  simp only [solveTrim,fromAdjacency,fromStream,fromArcs,fromPayload,positionTables,setup_size,
    Registers.size,Cslib.Program.Code.size]

theorem builder_size :
    (builder (Fin n) (Finset.univ : Finset (Fin m)) b).size =
    (builder (Fin 0) (Finset.univ : Finset (Fin 0)) 0).size := by
  simp only [builder,withForest,tables_size,spokeGame,splitGame,regionalGame,withLayers,playGame,playRound,
    guardReply,transferGame,extractMatch,extraction_size,pruneFinish,solveTrim_size,buildTrimArcs_size,
    runPrune_size,newLayer_size,solveMatch_size,writeCaps_size,trimWithCut,trimWithArcs,
    trimGame,trimProposal,trimWorkspace,matchProposal,useWorkspace,Record.withSaved,
    reserveForest,Registers.size,Extractor.initializeForest,Cslib.Program.Code.size]
  rfl

end GraphAlgorithms.Congestion.Network.Compiler
