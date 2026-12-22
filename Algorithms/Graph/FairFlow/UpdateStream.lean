import Algorithms.Graph.FairFlow.OrderedLayer
import Algorithms.Graph.FairFlow.Theory.RestrictTransfers

/-! A matching update is specified by a local shipment list and the
surviving set. Their sparse encoding determines all later projections. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {A W U L : Finset V} {P : V → V} {xs : List (Shipment V)} {y y' : Position V}
    {φ ε : ℝ} {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ}

structure UpdateStream (G : Network V E) (P : V → V) (A : Finset V)
    (y y' : Position V) (xs : List (Shipment V)) : Prop where
  localKeys : LocalTransfers A xs
  size : xs.length ≤ A.card + (live (G.induced A).cap).card
  subset : y'.active ⊆ A
  joint : let d := masked y'.active (G.rootWeight P A)
          Coupling d (completeMatching d (shipments xs))
  rows : let d := masked y'.active (G.rootWeight P A)
         y'.rows = diffuse d (completeMatching d (shipments xs)) y.rows

theorem UpdateStream.advances (h : UpdateStream G P A y y' xs) :
    Advances A y y' (orderedLayer G A (masked y'.active (G.rootWeight P A)) xs h.size) :=
  orderedLayer_advances h.subset h.size h.joint h.rows

def transfersIn (G : Network V E) (P : V → V) (A W L : Finset V) (φ : ℝ)
    (S : Finset (V ⊕ Option Bool)) (j : E ⊕ Option Bool × V → ℝ) :=
  (G.gameTransfers P A W L φ S j).entries

theorem local_of_fair {nn : ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v}
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A) :
    LocalTransfers A (transfersIn G P A W L φ S j) := by
  let z := G.gameTransfers P A W L φ S j
  have m := h.game_matching he small hp sub
  have nd (v) : 0 ≤ G.rootWeight P A v := G.degree_nonneg _ _
  have inside : W \ leaves S ⊆ A := sdiff_subset.trans sub
  obtain ⟨cover,hb,hr,_⟩ := h.game_supply he small hp sub
  exact Matching.local_entries (xs := z.entries) m.1 inside nd (fast_positive cover hb hr)

theorem update_of_fair {nn : ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v}
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A)
    (act : y'.active = W \ leaves S)
    (rows : let d := masked (W \ leaves S) (G.rootWeight P A)
            y'.rows = diffuse d (completeMatching d (G.gameExtraction P A W L φ S j).1) y.rows) :
    UpdateStream G P A y y' (transfersIn G P A W L φ S j) := by
  have m := h.game_matching he small hp sub
  have nd (v) : 0 ≤ G.rootWeight P A v := G.degree_nonneg _ _
  have inside : W \ leaves S ⊆ A := sdiff_subset.trans sub
  refine ⟨local_of_fair h he small hp sub,m.2.2.2.2.2,act.symm ▸ inside,?_,?_⟩
  · dsimp only
    rw [act]
    exact (m.1.coupling nd).1
  dsimp only
  rw [act]
  exact rows

end GraphAlgorithms.Congestion.Network.Traversal
