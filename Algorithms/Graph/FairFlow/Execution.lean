import Algorithms.Graph.FairFlow.Budget
import Algorithms.Graph.FairFlow.Restore
import Algorithms.Graph.FairFlow.Final
import Algorithms.Graph.FairFlow.Bits

/-! A single success event for the fair-bit generator, the construction
trace, every application of the hierarchy and all later flow requests.
The local representation charge H is still an explicit parameter. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Cslib RAMLib.Words Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E) (H : ℕ)

theorem measured_computed {G : Network V E} {b : ℕ} {t : Tape V b (confidence b b)}
    (h : G.measuredCalls b t) : G.computedCalls b t := by
  let _ : FairRoutine V E := computedRoutine b
  exact SC.During.mono h (fun _ _ ok _ m => (ok _ m).2.1)

def Recorded (G : Network V E) (b H : ℕ) (t : Tape V b (confidence b b)) :=
  letI : FairRoutine V E := computedRoutine b
  let k := confidence b b
  G.measuredCalls b t ∧
  G.BoundaryRun (numberedLayers (G.partitions b t)) (fairWidth b+b+1) b ∧
  ∃ cost, G.ConstructionRun b k (fairWidth b) (G.scheduledFee b) H t cost ∧
    cost ≤ 2^57*(scheduledRate b+H+1)*b^6*(Fintype.card V+2*Fintype.card E)

structure Certificate (t : G.Sample) : Prop where
  scale : G.UnitRun
  compact : G.CompactRun
  setup : G.SetupRun
  unscale : ∀ o f, G.RestoreRun o f
  applications : G.SampleOK t
  construction : G.solverGraph.Recorded G.autoBits H t
  ordered : ∀ π, G.AllFlowsAlong (G.sampled t) π

theorem Certificate.flows {G : Network V E} {H : ℕ} {t : G.Sample} (c : G.Certificate H t) :
    G.AllFlows (G.sampled t) := c.ordered (Equiv.refl _)

theorem Certificate.compacted {G : Network V E} {H : ℕ} {t : G.Sample} (c : G.Certificate H t) :
    G.AllFlowsAlong (G.sampled t) (orderPerm G.liveOrder) := c.ordered _

theorem sampled_certificate : SC.risk (G.Certificate H) ≤ 1/2^G.autoBits := by
  have g := G.solver_input
  apply le_trans _ (g.scheduled H)
  apply SC.risk_mono
  rintro t ⟨good,quality,calls,boundaries,_,_,_,bill⟩
  have size := G.sampled_size t
  have norm := G.solver_approximates.mp good
  have ok := G.normalized_approximates (zero_le_one.trans (quality_bound g.pos).1) norm
  refine ⟨G.unit_run,G.compact_run,G.setup_run,G.restore_run,
    ⟨measured_computed calls,size,ok,quality,ok.evaluates (by unfold fairWidth; omega) ?_⟩,
    ⟨calls,boundaries,bill⟩,fun π => G.allFlowsAlong π ?_ norm quality⟩
  · exact G.sampled_room t
  simp only [sampled,partitions,levels_length,generate_length]

theorem sampled_execution (e : V ≃ Fin (Fintype.card V)) :
    G.Generated e (G.Certificate H) :=
  G.sampled_law e (G.sampled_certificate H)

end GraphAlgorithms.Congestion.Network
