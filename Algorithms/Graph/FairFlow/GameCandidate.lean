import Algorithms.Graph.FairFlow.UpdateStream
import Algorithms.Graph.FairFlow.SpokeBlock

/-! Identify the actual transfer stream of a live round, including the
case of ties in the weighted split. Validation is available from the
same measured visit used for the trimming call. -/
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

def gameResult (G : Network V E) (b : ℕ) (ps : List (V → V)) (A W L : Finset V)
    (nn : ∀ i v, v ∈ A → 0 ≤ gameCaps G b (last id ps) A W L i v) :=
  G.candidate b ps A (gameCaps G b (last id ps) A W L) nn

theorem game_candidate (ok : G.ComputedVisit b ps A)
    (g : G.Game (last id ps) A (conductance b) T) (sub : y.active ⊆ A)
    (go : ¬G.stopped (last id ps) A y.active) (ε : V → Bool) :
    letI : FairRoutine V E := computedRoutine b
    let P := last id ps
    let L := gameSide y.active (G.rootWeight P A) (projection y.rows ε)
    ∀ nn, let z := gameResult G b ps A y.active L nn
          let next := G.policy ps b K A y ε
          next.active = y.active \ leaves z.1 ∧
            UpdateStream G P A y next (transfersIn G P A y.active L (conductance b) z.1 z.2) := by
  let _ : FairRoutine V E := computedRoutine b
  intro P L nn z next
  have he := g.params.1.le
  have small : tolerance T ≤ 1 := g.params.2.1.trans (by norm_num)
  have pos : 0 < ∑ v ∈ y.active, G.rootWeight P A v := by linarith [g.mass go,g.pos]
  have good : G.Game P A (conductance b) T ∧ y.active ⊆ A ∧
      0 < ∑ v ∈ y.active, G.rootWeight P A v := ⟨g,sub,pos⟩
  have eq := (ok.1 y.active L nn).2 (by linarith) (by linarith)
  have fair : (G.attach A (G.gameSpokes P A y.active L (tolerance T) (conductance b)) nn).Fair
      (.inr source) (.inr sink) (1+tolerance T) z.1 z.2 := by
    have accepted := ((computedRoutine b).solve G ps A (gameCaps G b P A y.active L)
      nn (1+tolerance T) (by linarith) (by linarith)).property
    unfold gameCaps P at accepted
    rw [eq] at accepted
    exact accepted
  have step : next = ⟨y.active \ leaves z.1,
      diffuse (masked (y.active \ leaves z.1) (G.rootWeight P A))
        (completeMatching (masked (y.active \ leaves z.1) (G.rootWeight P A))
          (G.gameExtraction P A y.active L (conductance b) z.1 z.2).1) y.rows⟩ := by
    unfold next policy
    rw [transition,ite_eq_right go]
    unfold P at good
    simp only [reply,dite_eq_left good,answer,respondTo]
    simp only [P,L,gameSide] at eq
    rw [eq]
    rfl
  have active := congrArg Position.active step
  exact ⟨active,update_of_fair fair he small g.hp sub active (congrArg Position.rows step)⟩

end GraphAlgorithms.Congestion.Network.Traversal
