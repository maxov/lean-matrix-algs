import Algorithms.Graph.FairFlow.Theory.Coordinates

/-! Renumber every partition with the same equivalence as the graph.
The local owner of a vertex in the new coordinates is obtained by
conjugating its partition label. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V W E D : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [Fintype E] [Fintype D]
    {G : Network V E} {ps : List (V → V)} {K : ℝ} {N : ℕ}
    (e : V ≃ W) (f : D ≃ E)

def numberLevels (ps : List (V → V)) := ps.map (fun P => e ∘ P ∘ e.symm)

def levelKeys (ps : List (V → V)) : Fin (numberLevels e ps).length × W ≃ Fin ps.length × V :=
  Equiv.prodCongr (finCongr (by simp [numberLevels])) e.symm

theorem tests_numbered (ps : List (V → V)) :
    testsAt (numberLevels e ps) =
      (fun i => (testsAt ps i).map e.toEmbedding) ∘ levelKeys e ps := by
  funext i
  ext v
  obtain ⟨u,rfl⟩ := e.surjective v
  simp [testsAt,levelKeys,numberLevels,Equiv.eq_symm_apply]

theorem Controls.levels (h : G.Controls (testsAt ps) K) :
    ((G.mapVertices e).reindex f).Controls (testsAt (numberLevels e ps)) K := by
  rw [tests_numbered]
  exact (h.coordinates e f).reindex _

theorem Dimensions.levels (h : G.Dimensions (testsAt ps) N) :
    ((G.mapVertices e).reindex f).Dimensions (testsAt (numberLevels e ps)) N := by
  rw [tests_numbered]
  exact (h.coordinates e f).reindex _

end GraphAlgorithms.Congestion.Network
