import Algorithms.Graph.FairFlow.BuildLevels
import Algorithms.Graph.FairFlow.Refined

/-! One successful construction supports the owner table in physical
level order. Reordering the tests may affect the selected cut, so the
solver guarantee is proved for that order directly. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {t : G.Sample} {H : ℕ} {u v : V}

theorem owner_run (G : Network V E) (t : G.Sample) :
    LevelOrder.Run id (G.partitionRows t) (fairWidth G.autoBits) :=
  LevelOrder.run _ _ (by unfold fairWidth; omega) (G.owner_limit t)

theorem owner_layout (G : Network V E) (t : G.Sample) (u : V) :
    let ps := G.refined t
    let N := (G.autoBits+4)*G.solverGraph.regionSize univ+3
    G.solverGraph.Dimensions (LevelOrder.tests ps) N ∧
      (Balance.ownerCells _ u (LevelOrder.layers ps)).length < Balance.stride N := by
  have len := G.refined_length t
  have dim := final_dimensions G.solverGraph (ps := G.refined t) (b := G.autoBits)
    (by rw [memberships_eq,card_univ,len])
  refine ⟨dim.reindex (LevelOrder.decode V (G.refined t).length),?_⟩
  have size := owner_final G.solverGraph len u
  rw [Balance.owner_length] at size ⊢
  exact size

theorem Certificate.owner_answer (h : G.Certificate H t) (ne : u ≠ v) {Y : ℕ} (pos : 0 < Y)
    {ε : ℝ} (he : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let ps := G.refined t
    LevelOrder.Run id (G.partitionRows t) (fairWidth G.autoBits) ∧
      G.RestoredAnswerFor (LevelOrder.tests ps) (LevelOrder.layers ps) u v Y ε := by
  let ps := G.refined t
  let b := G.autoBits
  let π := orderPerm G.liveOrder
  have g := G.normalized_input.reindex π
  have len := G.refined_length t
  obtain ⟨dim,size⟩ := G.owner_layout t u
  have good := (G.normalized_approximates_iff
    (zero_le_one.trans (quality_bound G.normalized_input.pos).1)).mpr h.refined.2.2.1
  have control := ((reindex_approximates π).mpr good).controls.reindex (LevelOrder.decode V ps.length)
  have qual := h.applications.2.2.2.1
  let z := G.solverGraph.fairAlgorithm (LevelOrder.tests ps) u v b (2^56*b^7) Y
  have bp : 0 < b := g.pos
  have fair : G.solverGraph.Fair u v (1+ε) z.1 z.2 :=
    control.fairAlgorithm ne g.ratio (by positivity : 0 < 2^56*b^7)
      (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using qual) pos he hi inv
  have orig := Fair.restore (G := G) ((reindex_fair π).mp fair)
  refine ⟨G.owner_run t,G.restored_run_for dim size ?_ ne pos ε,?_,orig,orig.sent he.le⟩
  · rw [Fintype.card_fin,len]; omega
  have ok := (accepts_iff ..).mpr fair
  unfold Balance.restoredResult Balance.result
  split
  · rfl
  next bad => exact (bad ok).elim

end GraphAlgorithms.Congestion.Network
