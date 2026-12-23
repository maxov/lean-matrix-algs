import Algorithms.Graph.FairFlow.VerifiedApproximator

/-! Execute one actual round of the hierarchy, including the stopped case.
The signs were paid for when the tape was sampled. The round pays for reading
them and moving to the next draw. The surrounding loop pays for its guard. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal Regional Cslib.GenericRAM

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Network V E) {w : ℕ}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "K" => confidence B B
local notation "T" => gameRounds B K
local notation "scratchSize" => forestSpace V (Subtype (· ∈ live G.cap)) B
local notation "limit" => G.pruneBase (G.regionalSpace scratchSize)
local notation "bg" => ForestTables G.solverGraph limit B w
local notation "state" => WithBackground bg (represented G.solverGraph limit)
local notation "frame" => RoundFrame G.solverGraph G.solverOrder G.tableStart
  (directory G.tableStart B N) w limit

local notation "matchCode" => transferGame (G.pruneBase 0)
  (extractMatch G.matchBase limit B G.extractionCode) COO.Diffusion.run
local notation "update" => Cslib.Program.Code.seq project
  (guardReply (Cslib.Program.Code.seq chooseSide (Cslib.Program.Code.seq (writeCaps B) matchCode)))
local notation "rate" => replyPrice B (splitPrice B+(91+(matchRate B+extractionRate B+274))+76)

attribute [local irreducible] playRound roundSigns advanceDraw project guardReply chooseSide writeCaps
  transferGame extractMatch extractionCode represented ForestTables

theorem matching_round_test (room : G.approximatorLimit < 2^w)
    (ps : List (V → V)) (l : Layout N) (x : Region V B K) (xs : List (Region V B K))
    (ys : List (V × List V)) (r : Fin T) (y : Position V) (s : D)
    (h : frame ps l x xs ys r.val s) (stored : state ps l x.vertices r.val y s.mem)
    (legal : G.solverGraph.Legal (last id ps) x.vertices (conductance B) T r.val y) :
    letI : FairRoutine V ↥(live G.cap) := computedRoutine B
    let next := G.solverGraph.policy ps B K x.vertices y (x.draws ⟨0,h.remaining⟩ r)
    ∃ t, ExecWithin w (playRound update) s t ((11+rate)*G.solverGraph.regionCharge B K x+2) ∧
      frame ps l x xs ys (r.val+1) t ∧ state ps l x.vertices (r.val+1) next t.mem ∧
      G.solverGraph.Legal (last id ps) x.vertices (conductance B) T (r.val+1) next ∧
      Preserved l limit s t := by
  let _ : FairRoutine V ↥(live G.cap) := computedRoutine B
  have stable : StableAbove bg limit := forest_stable room
  have transfers := match_transfers stable ForestTables.tests (G.extraction_spec room)
  have reply := record_transfers (G := G) (extra := proposalSpace N M B+scratchSize)
    transfers (layerWriter (V := V) w (G.pruneBase 0) limit)
  have move := reply.updates stable G.solver_input (split_room (G := G))
  exact h.turn (I := state ps l x.vertices) (game := update) (H := rate) r stored legal
    (move.scratch ps l x.vertices _ _ s) (fun d ready data =>
      move.step ps l x xs ys r y d ready data legal _)

end GraphAlgorithms.Congestion.Network
