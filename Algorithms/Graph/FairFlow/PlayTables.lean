import Algorithms.Graph.FairFlow.PruneCall
import Algorithms.Graph.FairFlow.TableMask

/-! The game and its setup preserve the level's read-only pruning data.
The final scan can use these tables after all the updates have run. -/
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
variable {F : ℕ} {finish : Block}

theorem TableMask.of_replies
    (reply : Replies G order b q a w H endAt game (tables G endAt w))
    (trim : Trims G order b q a w F endAt (WithTests G endAt w (represented G endAt)) finish)
    (room : bound (top+N+N) N b+11+N ≤ endAt) :
    TableMask G order b q a w (layerPrice b H F) endAt (withLayers game finish) := by
  rintro ps l d A u xs ys s x ⟨call,data⟩
  exact MaskFor.of_replies tables_stable reply trim room ps l d A u xs ys s
    ⟨call,data call.vertices.2⟩

def pruneFinish (b r : ℕ) (finish : Block) :=
  trimGame (.seq (trimWorkspace removedColumn) (.seq (trimWorkspace (runPrune b r)) finish))

def finishPrice (b F : ℕ) := 91+(67+(prunePrice b+F)+8)

theorem CompactTrims.pruned (h : CompactTrims G order b q a w F endAt
    (WithTests G endAt w (Pruned G b)) finish)
    (space : bound (top+N+N) N b+roundRegs.length+4*N+N ≤ endAt) :
    Trims G order b q a w (finishPrice b F) endAt (WithTests G endAt w (represented G endAt))
      (pruneFinish b endAt finish) := by
  have removed := (h.prune space).prependStep
    ((prepareRemoved (by omega)).frame tables_stable)
  exact removed.expand.prepend ((prepareSupply (by omega)).frame tables_stable)

end GraphAlgorithms.Congestion.Network.Traversal
