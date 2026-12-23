import Algorithms.Graph.FairFlow.CompileSplit
import Algorithms.Graph.FairFlow.PrepareMatch
import Algorithms.Graph.FairFlow.SpokeCall

/-! Construct the three star capacities for the matching instance in
the workspace already reserved for selecting the source side. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
variable [DecidableEq V] [Fintype E] [DecidableEq E] {order : Fin m ≃ E}
    {tape : Tape V b (confidence b b)} {game : Block}
local notation "top" => Incidences.limit a N m
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}

def HasCaps (G : Network V E) (b : ℕ) : MatchMemory V :=
  fun ps A W L j mem => HasSide ps A W L j mem ∧
    SpokeRows A (gameCaps G b (last id ps) A W L) (capStart j A.card) mem

theorem MatchingReplies.spokes {B : Background V}
    (h : MatchingReplies G order b q a w H endAt (MatchWith B (HasCaps G b)) game)
    (stable : StableAbove B endAt) :
    SplitReplies G order b q a w (91+H) endAt (.seq (writeCaps b) game) B := by
  apply MatchingReplies.split
  apply h.prepend
  intro ps l x xs ys r y j ε d frame _ _ data
  obtain ⟨input,_,side,extra⟩ := data
  obtain ⟨v,go,fr,base,caps,pick,safe⟩ := frame.spokes r.isLt (gameSide_subset _ _ _)
    input.ptr input.lo input.fit input.state.2 input.weights side
  have next := input.keep (other := v.mem) (fun i hi => safe i (.inl hi))
  have size := G.induced_size x.vertices
  have lo := input.lo
  have layer : l.layers = l.limit+savedRound.length+1 := rfl
  have le := frame.toCall.bounds.2.2.2.bounds
  exact ⟨v,go.mono (by unfold regionCharge; omega),fr,
    ⟨next,base,⟨pick,caps⟩,stable ps _ _ extra (fun i hi => safe i (by omega))⟩,
    fun i hi => safe i (by omega)⟩

/-- Turn a matching kernel into the policy update on a projected draw.
The mass guard skips a stopped position. Only live positions select a side,
write the star capacities and record a new layer. -/
theorem MatchingReplies.updates {B : Background V}
    (reply : MatchingReplies G order b q a w H endAt (MatchWith B (HasCaps G b)) game)
    (stable : StableAbove B endAt) (input : G.Input b)
    (room : SideRoom G b (top+N+N) endAt) :
    RoundStep G order b q a w (replyPrice b (splitPrice b+(91+H)+76)) endAt
      (WithBackground B (represented G endAt))
      (.seq project (guardReply (.seq chooseSide (.seq (writeCaps b) game)))) := by
  have split := (reply.spokes stable).live stable input room
  exact (split.guarded stable).updates stable

end GraphAlgorithms.Congestion.Network.Traversal

namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Traversal
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game finish : Block} {H F extra : ℕ}
local notation "B" => G.autoBits
local notation "dir" => directory G.tableStart B (Fintype.card V)

def spokeGame (b : ℕ) (game finish : Block) := splitGame (.seq (writeCaps b) game) finish

theorem compile_spokes
    (reply : MatchingReplies G.solverGraph G.solverOrder B G.tableStart dir
      (G.approxWidth (spokeGame B game finish) (G.splitSpace extra)) H
      (G.approxSpace (G.splitSpace extra)) (HasCaps G.solverGraph B) game)
    (trim : Trims G.solverGraph G.solverOrder B G.tableStart dir
      (G.approxWidth (spokeGame B game finish) (G.splitSpace extra)) F
      (G.approxSpace (G.splitSpace extra))
      (represented G.solverGraph (G.approxSpace (G.splitSpace extra))) finish) :
    G.Compiled (spokeGame B game finish) (layerPrice B (splitPrice B+(91+H)+76) F)
      (G.splitSpace extra) :=
  compile_split ((reply.withBackground _).spokes (fun _ _ _ _ _ => trivial)) trim

end GraphAlgorithms.Congestion.Network
