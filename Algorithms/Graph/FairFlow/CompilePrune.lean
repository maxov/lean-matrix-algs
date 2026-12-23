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

/-- Successive phases reuse the same space after the regional buffers.
These are alternative high-water marks, never additive reservations. -/
structure PruneWorkspace (base n limit : ℕ) : Prop where
  tables : base+3 ≤ limit
  history : base+11+n ≤ limit
  cut : base+roundRegs.length+n ≤ limit
  survivors : base+roundRegs.length+n+n ≤ limit
  arcs : base+roundRegs.length+3*n ≤ limit
  tests : base+roundRegs.length+4*n+n ≤ limit

omit [DecidableEq E] [DecidableEq V] in
theorem prune_workspace (G : Network V E) (extra : ℕ) :
    PruneWorkspace (bound (G.hierarchyBase+N) N G.autoBits) N (G.pruneBase extra) := by
  have := prune_space (G := G) extra
  have : 11 ≤ roundRegs.length := by decide
  constructor <;> omega

theorem prune_mask {w : ℕ} {P : Background V}
    (stable : StableAbove P (G.pruneBase extra))
    (table : ∀ ps mem, P ps mem → TestTables G.solverGraph ps (G.pruneBase extra) w mem)
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      w H (G.pruneBase extra) (MatchWith P (HasCaps G.solverGraph B)) game)
    (trim : CompactTrims G.solverGraph G.solverOrder B G.tableStart dir
      w F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) w
        (Pruned G.solverGraph B)) finish) :
    MaskFor G.solverGraph B w (layerPrice B (splitPrice B+(91+H)+76) (finishPrice B F))
      (G.pruneBase extra) (spokeGame B game (pruneFinish B (G.pruneBase extra) finish))
      (fun ps l x d => Call G.solverGraph G.solverOrder G.tableStart dir w
        (G.pruneBase extra) ps l x d ∧ P ps d.mem) := by
  have space := G.prune_workspace extra
  have updates := reply.updates stable G.solver_input (split_room (G := G))
  have rest := trim.pruned space.tests
  refine MaskFor.of_updates stable updates ?_ space.history
  intro ps l x xs ys y d rounds fr data
  exact rest ps l x xs ys y d fr ⟨data.1,table _ _ data.2⟩

theorem compile_prune
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      (G.pruneWidth game finish extra) H (G.pruneBase extra)
        (Traversal.TableCaps G.solverGraph B (G.pruneBase extra) (G.pruneWidth game finish extra)) game)
    (trim : CompactTrims G.solverGraph G.solverOrder B G.tableStart dir
      (G.pruneWidth game finish extra) F (G.pruneBase extra)
      (WithTests G.solverGraph (G.pruneBase extra) (G.pruneWidth game finish extra)
        (Pruned G.solverGraph B)) finish) :
    G.CompiledUsing (G.pruneCode game finish extra) (pruneRate B H F) (G.pruneLimit extra) := by
  have fit : finishLimit G.hierarchyBase N B ≤ G.pruneLimit extra := by
    unfold pruneLimit testLimit pruneBase approxSpace
    omega
  apply compile_using fit
  intro room
  have run : TableMask G.solverGraph G.solverOrder B G.tableStart dir
      (G.pruneWidth game finish extra) (layerPrice B (splitPrice B+(91+H)+76) (finishPrice B F))
      (G.pruneBase extra) (spokeGame B game (pruneFinish B (G.pruneBase extra) finish)) := by
    intro ps l d A u xs ys s x h
    exact prune_mask tables_stable (fun _ _ h => h) reply trim ps l d A u xs ys s
      ⟨h.1,h.2 h.1.vertices.2⟩
  exact run.buildRows (G.prune_workspace extra).tables room

end GraphAlgorithms.Congestion.Network
