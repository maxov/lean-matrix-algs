import Algorithms.Graph.FairFlow.BuildLevels
import Algorithms.Graph.FairFlow.RestoredProgram

/-! The concrete suffix scan uses the same success event as the mathematical
hierarchy. Every subsequent demand and transpose query can use these names. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E)

def partitionRows (t : G.Sample) :=
  let b := G.autoBits
  letI : FairRoutine V ↥(live G.cap) := computedRoutine b
  (G.solverGraph.generate b (confidence b b) t).1

def refined (t : G.Sample) := concreteLevels (Fintype.equivFin V) id (G.partitionRows t)

theorem refined_same (t : G.Sample) :
    List.Forall₂ SamePartition (G.sampled t) (G.refined t) :=
  concreteLevels_same _ _ _

theorem refined_length (t : G.Sample) : (G.refined t).length = G.autoBits+1 := by
  rw [← (G.refined_same t).length_eq]
  simp only [sampled,partitions,levels_length,generate_length]

theorem partitionRows_length (t : G.Sample) : (G.partitionRows t).length = G.autoBits := by
  simp only [partitionRows,generate_length]

theorem owner_limit (t : G.Sample) :
    LevelOrder.limit (Fintype.card V) (G.partitionRows t).length < 2^fairWidth G.autoBits := by
  have n := G.normalized_input.card_bound.1
  have b := Nat.lt_two_pow_self (n := G.autoBits)
  have prod := Nat.mul_le_mul b.le n
  have square := Nat.mul_le_mul n n
  have pos := Nat.two_pow_pos G.autoBits
  have le := Nat.le_mul_of_pos_right (2^G.autoBits) pos
  rw [LevelOrder.limit,Refinement.scratch,G.partitionRows_length,fairWidth,pow_add,two_mul,pow_add,
    Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem refinement_run (t : G.Sample) :
    Refinement.Run (Fintype.equivFin V) id (G.partitionRows t) (fairWidth G.autoBits) := by
  have room := G.owner_limit t
  unfold LevelOrder.limit at room
  apply Refinement.run _ _ _ (by unfold fairWidth; omega)
  · rw [G.partitionRows_length]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold fairWidth; omega))
  omega

variable {G} {H : ℕ} {t : G.Sample}

theorem Certificate.refined (h : G.Certificate H t) :
    let b := G.autoBits
    let K := qualityBound b (confidence b b)
    let qs := G.refined t
    Refinement.Run (Fintype.equivFin V) id (G.partitionRows t) (fairWidth b) ∧
      memberships univ qs = (b+1)*Fintype.card V ∧
      G.Approximates qs K ∧ G.Evaluates qs K (fairWidth b) := by
  have good := h.applications.2.2.1.relabel (G.refined_same t)
  have len : memberships univ (G.refined t) = memberships univ (G.sampled t) := by
    rw [memberships_eq,memberships_eq,(G.refined_same t).length_eq]
  exact ⟨G.refinement_run t,len.trans (G.sampled_size t),good,
    good.evaluates (by unfold fairWidth; omega) (by rw [len]; exact G.sampled_room t)⟩

theorem Certificate.refined_flows (h : G.Certificate H t) :
    G.AllFlowsAlong (G.refined t) (orderPerm G.liveOrder) := by
  have pos := (zero_le_one.trans (quality_bound G.normalized_input.pos).1)
  exact G.allFlowsAlong _ (G.refined_length t)
    ((G.normalized_approximates_iff pos).mpr h.refined.2.2.1) h.applications.2.2.2.1

theorem Certificate.refined_answer (h : G.Certificate H t) {u v : V}
    (ne : u ≠ v) {Y : ℕ} (pos : 0 < Y) {ε : ℝ} (he : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    G.RestoredAnswer (G.refined t) u v Y ε :=
  h.refined_flows.restored (G.refined_length t) ne pos he hi inv

end GraphAlgorithms.Congestion.Network
