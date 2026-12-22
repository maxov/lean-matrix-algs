import Algorithms.Graph.FairFlow.CompileSpokes
import Algorithms.Graph.FairFlow.PlayTables
import Algorithms.Graph.FairFlow.TablePrice

/-! Compile the online algorithm through every pruning test. Only
matching replies and the post-pruning fair cut remain parameters. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B N

def Traversal.TableCaps (G : Network V E) (b r w : ℕ) : MatchMemory V :=
  MatchWith (tables G r w) (HasCaps G b)

def pruneBase (G : Network V E) (extra : ℕ) := G.approxSpace (G.splitSpace extra)

def pruneLimit (G : Network V E) (extra : ℕ) :=
  testLimit (G.pruneBase extra) G.autoBits (Fintype.card V)

def pruneCode (G : Network V E) (game finish : Block) (extra : ℕ) :=
  fromTables (G.pruneBase extra) (spokeGame G.autoBits game
    (pruneFinish G.autoBits (G.pruneBase extra) finish))

def pruneWidth (G : Network V E) (game finish : Block) (extra : ℕ) :=
  G.widthUsing (G.pruneCode game finish extra) (G.pruneLimit extra)

def pruneRate (b H F : ℕ) :=
  tablePrice b (layerPrice b (splitPrice b+(91+H)+76) (finishPrice b F))

omit [DecidableEq E] [DecidableEq V] in
theorem prune_space (extra : ℕ) :
    bound (G.hierarchyBase+N) N B+roundRegs.length+5*N ≤ G.pruneBase extra := by
  unfold pruneBase approxSpace splitSpace historySpace sideSpace finishLimit
  omega

theorem compile_prune
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      (G.pruneWidth game finish extra) H (G.pruneBase extra)
        (Traversal.TableCaps G.solverGraph B (G.pruneBase extra) (G.pruneWidth game finish extra)) game)
    (trim : CompactTrims G.solverGraph G.solverOrder B G.tableStart dir
      (G.pruneWidth game finish extra) F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) (G.pruneWidth game finish extra)
        (Pruned G.solverGraph B)) finish) :
    G.CompiledUsing (G.pruneCode game finish extra) (pruneRate B H F) (G.pruneLimit extra) := by
  have space := prune_space (G := G) extra
  have fit : finishLimit G.hierarchyBase N B ≤ G.pruneLimit extra := by
    unfold pruneLimit testLimit pruneBase approxSpace
    omega
  apply compile_using fit
  intro room
  have replies := ((reply.spokes tables_stable).live tables_stable G.solver_input
    (split_room (G := G))).guarded tables_stable
  have sizes : 11 ≤ roundRegs.length := by decide
  have run := TableMask.of_replies replies (trim.pruned (by
    change bound (G.hierarchyBase+N) N B+roundRegs.length+4*N+N ≤ _
    omega)) (by change bound (G.hierarchyBase+N) N B+11+N ≤ _; omega)
  exact run.buildRows (by change bound (G.hierarchyBase+N) N B+3 ≤ _; omega) room

end GraphAlgorithms.Congestion.Network
