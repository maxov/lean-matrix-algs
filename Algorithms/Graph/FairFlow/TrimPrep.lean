import Algorithms.Graph.FairFlow.MatchRegion

/-! A preparation step can change the regional representation while
carrying additional read-only data through to the next step. -/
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
variable {P Q : GameMemory V} {prep : Block} {F : ℕ}

def TrimPrep (G : Network V E) (order : Fin m ≃ E) (b q a w F endAt : ℕ)
    (P Q : GameMemory V) (prep : Block) :=
  ∀ ps l (x : Region V b (confidence b b)) xs ys y d,
    let rounds := gameRounds b (confidence b b)
    RoundFrame G order q a w endAt ps l x xs ys rounds d → P ps l x.vertices rounds y d.mem →
    G.Legal (last id ps) x.vertices (conductance b) rounds rounds y →
    ∃ u, ExecWithin w prep d u (F*G.regionCharge b (confidence b b) x) ∧
      RoundFrame G order q a w endAt ps l x xs ys rounds u ∧
      Q ps l x.vertices rounds y u.mem ∧ Preserved l endAt d u

theorem TrimPrep.frame {R : Background V}
    (step : TrimPrep G order b q a w F endAt P Q prep) (stable : StableAbove R endAt) :
    TrimPrep G order b q a w F endAt (WithBackground R P) (WithBackground R Q) prep := by
  intro ps l x xs ys y d rounds fr data legal
  obtain ⟨t,go,out,ready,safe⟩ := step ps l x xs ys y d fr data.1 legal
  exact ⟨t,go,out,⟨ready,stable ps _ _ data.2 (fun j hj => safe j (.inr hj))⟩,safe⟩

theorem Trims.prepend (h : Trims G order b q a w H endAt Q game)
    (step : TrimPrep G order b q a w F endAt P Q prep) :
    Trims G order b q a w (F+H) endAt P (.seq prep game) := by
  intro ps l x xs ys y d rounds fr data legal
  obtain ⟨t,run,ready,next,safe⟩ := step ps l x xs ys y d fr data legal
  obtain ⟨u,go,active,wt,ptr,mask,keep⟩ := h ps l x xs ys y t ready next legal
  exact ⟨u,(run.seq go).mono (by rw [Nat.add_mul]),active,wt,ptr,mask,
    fun i hi => (keep i hi).trans (safe i hi)⟩

end GraphAlgorithms.Congestion.Network.Traversal
