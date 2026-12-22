import Algorithms.Graph.FairFlow.AppendLayer
import Algorithms.Graph.FairFlow.PrepareMatch

/-! The producer emits only the new COO record and flags. Replay
of the next position follows from the previous history and a proof
that this record implements one diffusion step. -/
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
variable {P : MatchMemory V}

def ProducesLayers (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ)
    (P : MatchMemory V) (game : Block) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys (r : Fin (gameRounds b (confidence b b))) y j ε d,
    RoundFrame G order q a w endAt ps l x xs ys r.val d →
    G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) r.val y →
    ¬G.stopped (last id ps) x.vertices y.active →
    MatchReady G endAt P ps l x.vertices r.val y j ε d →
      ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G order q a w endAt ps l x xs ys r.val u ∧
        LayerOutput G l x.vertices y (G.policy ps b (confidence b b) x.vertices y ε) j endAt u ∧
        (∀ k, l.layers ≤ k → k < j → u.mem k = d.mem k) ∧ Preserved l endAt d u

theorem ProducesLayers.replies (h : ProducesLayers G order b q a w H endAt P game) :
    MatchingReplies G order b q a w (H+4) endAt P (.seq game closeLayer) := by
  intro ps l x xs ys r y j ε d frame legal stop data
  obtain ⟨u,go,fr,out,old,safe⟩ := h ps l x xs ys r y j ε d frame legal stop data
  obtain ⟨t,run,f,state,keep⟩ := data.1.state.1.append data.1.ptr fr out old
  exact ⟨t,(go.seq run.within).mono (by rw [Nat.add_mul,regionCharge]; omega),
    f,state,fun i hi => (keep i hi).trans (safe i hi)⟩

end GraphAlgorithms.Congestion.Network.Traversal
