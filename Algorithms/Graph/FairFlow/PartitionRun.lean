import Algorithms.Graph.FairFlow.OwnerRun
import Algorithms.Graph.FairFlow.PrepareLevels

/-! One execution from the generated partition arrays to a validated
flow and cut in the original network. The caller supplies the compact
graph, retained edge indices, scale and solver parameters as before. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {t : G.Sample} {H : ℕ} {u v : V}

def PartitionRun (G : Network V E) (t : G.Sample) (u v : V) (Y : ℕ) (ε : ℝ) :=
  let b := G.autoBits
  let w := max (fairWidth b) (Cslib.WordRAM.logWidth 8 (Fintype.card E))
  let N := (b+4)*G.solverGraph.regionSize univ+3
  LevelOrder.RunFromRows G (G.partitionRows t) N b w
    (iterations b (2^56*b^7) Y) b (stages b Y) u v (1/(precision b Y : ℝ)) (1+ε)

theorem partition_run (G : Network V E) (t : G.Sample) (ne : u ≠ v)
    {Y : ℕ} (pos : 0 < Y) (ε : ℝ) : G.PartitionRun t u v Y ε := by
  have g := G.normalized_input.reindex (orderPerm G.liveOrder)
  have bp := g.pos
  have fit := g.room univ
  have square := G.owner_limit t
  unfold LevelOrder.limit at square
  have wide := Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_max_left (fairWidth G.autoBits) (Cslib.WordRAM.logWidth 8 (Fintype.card E)))
  obtain ⟨dim,size⟩ := G.owner_layout t u
  apply LevelOrder.run_from_rows (ps := G.partitionRows t) dim (le_max_right ..) (fit.trans_le wide)
    (by omega) size (by rw [G.partitionRows_length]; omega) ne
  unfold precision
  positivity

theorem Certificate.partition_answer (h : G.Certificate H t) (ne : u ≠ v)
    {Y : ℕ} (pos : 0 < Y) {ε : ℝ} (he : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    G.PartitionRun t u v Y ε ∧
      G.ValidatedAnswer (LevelOrder.tests (G.refined t)) u v Y ε :=
  ⟨G.partition_run t ne pos ε,(h.owner_answer ne pos he hi inv).2.2⟩

end GraphAlgorithms.Congestion.Network
