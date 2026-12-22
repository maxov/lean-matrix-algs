import Algorithms.Graph.FairFlow.GuardReply
import Algorithms.Graph.FairFlow.ApproxWidth

/-! Reserve the complete projection history in the online compiler.
Only non-stopped matching replies and final trimming are parameters. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits
local notation "T" => gameRounds B (confidence B B)
local notation "dir" => directory G.tableStart B (Fintype.card V)

def historySpace (G : Network V E) :=
  11+Fintype.card V+gameRounds G.autoBits (confidence G.autoBits G.autoBits)*
    (12*(Fintype.card V+2*Fintype.card ↥(live G.cap))+3)

omit [DecidableEq E] in
theorem history_capacity {l : Layout (Fintype.card V)} {A : Finset V} {i : ℕ}
    (fit : l.limit ≤ bound (G.hierarchyBase+N) N B) (len : i ≤ T) :
    l.layers+i*(12*G.normalized.regionSize A+3)+A.card+extra ≤
      G.approxSpace (G.historySpace+extra) := by
  have le : G.normalized.regionSize A ≤ N+2*Fintype.card ↥(live G.cap) :=
    (G.normalized.region_mono (subset_univ A)).trans G.normalized.records_total.le
  have cap := Nat.mul_le_mul len
    (Nat.add_le_add_right (Nat.mul_le_mul_left 12 le) 3)
  have size : l.layers = l.limit+10+1 := rfl
  have := card_le_univ A
  unfold approxSpace finishLimit historySpace
  omega

omit [DecidableEq E] in
theorem history_room {l : Layout (Fintype.card V)} {A : Finset V}
    {ls : G.normalized.Stack A}
    (fit : l.limit ≤ bound (G.hierarchyBase+N) N B) (len : ls.length ≤ T) :
    l.layers+(COO.Chain.cells (Traversal.operator A) ls).length+A.card+extra ≤
      G.approxSpace (G.historySpace+extra) := by
  have := history_capacity (G := G) (A := A) (extra := extra) fit len
  have := layerSpace ls
  omega

def regionalGame (game finish : Block) := withLayers (guardReply game) finish

theorem compile_game
    (reply : LiveReplies G.normalized G.liveOrder B G.tableStart dir
      (G.approxWidth (regionalGame game finish) (G.historySpace+extra)) H
      (G.approxSpace (G.historySpace+extra)) game)
    (trim : Trims G.normalized G.liveOrder B G.tableStart dir
      (G.approxWidth (regionalGame game finish) (G.historySpace+extra)) F
      (G.approxSpace (G.historySpace+extra))
      (represented G.normalized (G.approxSpace (G.historySpace+extra))) finish) :
    G.Compiled (regionalGame game finish) (layerPrice B (H+76) F) (G.historySpace+extra) := by
  apply compile_approximator
  apply LocalMask.of_replies reply.guarded trim
  change bound (G.hierarchyBase+N) N B+11+N ≤ _
  unfold approxSpace finishLimit historySpace
  omega

end GraphAlgorithms.Congestion.Network
