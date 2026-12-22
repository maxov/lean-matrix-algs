import Algorithms.Graph.FairFlow.SignRows
import Algorithms.Graph.FairFlow.Construction
import Algorithms.Graph.Congestion.GraphHierarchy

/-! A regional mask call uses only the local state. Its hypotheses
include the measured solver guarantees for this visit, the completed
partition rows and the words for just this game's draw. -/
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

def metadata (q b n : ℕ) : Cells :=
  [.inl q,.inl (depth b),.inl (gameRounds b (confidence b b)*n)]

structure Draws (q a : ℕ) (tape : Tape V b (confidence b b)) (s : D) : Prop where
  start : 3 ≤ q
  space : q+signCount b N+3 = a
  words : Table s q tape
  info : OutputsSlice s.mem (a-3) (metadata q b N)

structure Call (G : Network V E) (order : Fin m ≃ E) (q a w endAt : ℕ)
    (ps : List (V → V)) (l : Layout N) (x : Region V b (confidence b b)) (s : D) : Prop where
  ok : G.MeasuredVisit b ps x.vertices
  positive : 0 < G.weight (last id ps) x.vertices
  remaining : 0 < x.remaining
  depthBound : x.remaining ≤ depth b
  level : ps.length < b
  layoutEq : l = layout N b (Incidences.limit a N m+N+N) ps.length
  space : q+signCount b N+3 = a
  limit : bound (Incidences.limit a N m+N+N) N b ≤ endAt
  room : endAt < 2^w
  weights : WeightInput G enumV (Incidences.lists G order) a (Incidences.limit a N m) w s
  rows : OutputsSlice s.mem (Incidences.limit a N m+N)
    ((id::ps).flatMap (Refinement.row enumV))
  info : OutputsSlice s.mem (a-3) (metadata q b N)
  signs : ∀ h : 0 < x.remaining,
    Signs s (drawBase q b N ps.length (depth b-x.remaining)) (x.draws ⟨0,h⟩)

/-- The surrounding traversal owns the stack and weight. Each preparation
step may strengthen the precondition on the local machine state. -/
def MaskFor (G : Network V E) (b w H endAt : ℕ) (game : Block)
    (P : List (V → V) → Layout (Fintype.card V) → Region V b (confidence b b) → D → Prop) : Prop :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l d A (u : Fin (d+1) → Draw V b (confidence b b)) xs ys s,
    let x := Region.mk (d+1) A u
    P ps l x s → Active l (Fintype.equivFin V) x xs ys s →
    Weighed G ps x s →
    ∃ t, ExecWithin w game s t (H*G.regionCharge b (confidence b b) x) ∧
      Active l (Fintype.equivFin V) x xs ys t ∧ Weighed G ps x t ∧
      Marked G ps l (Fintype.equivFin V) A (u 0) t ∧ Preserved l endAt s t

def LocalMask (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ) (game : Block) :=
  MaskFor G b w H endAt game (Call G order q a w endAt)

end GraphAlgorithms.Congestion.Network.Traversal
