import Algorithms.Graph.FairFlow.LevelOrder
import Algorithms.Graph.FairFlow.Construction
import Algorithms.Graph.FairFlow.Theory.LocalLevels
import Algorithms.Graph.FairFlow.Theory.NumberLevels

/-! Solve in physical order using all local partition rows, allowing
repetitions. Only the retained vertex and edge orders matter. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Finset MatrixAlgorithms.Order
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Network V E} {U A : Finset V} {k b : ℕ} {ps : List (V → V)}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
    (o : Fin k ≃ ↥U) (e : Equiv.Perm ↥(retained U))
    (f : Equiv.Perm ↥(live (G.attach U c nn).cap))
local notation "H" => reindex (mapVertices (compact G U c nn) e) f
local notation "parts'" => numberLevels e (parts o ps)
local notation "C" => LevelOrder.tests parts'
local notation "N" => (b+4)*G.regionSize A+3
local notation "K" => oracleQuality b (confidence b b)
local notation "s" => e (hub U source)
local notation "t" => e (hub U sink)

theorem scheduled (g : G.Input b) (h : G.Ready U c nn ps K N) (depth : ps.length ≤ b) :
    ScheduledRun H C (LevelOrder.layers parts') (space N ps.length) b s t := by
  have dim := ((dimensions o h).levels e f).reindex (LevelOrder.decode _ (parts').length)
  have len : (parts').length = ps.length+1 := by
    rw [numberLevels,List.length_map,parts_length]
  apply dim.scheduledRun g.pos
  · have := g.room_with_hubs A
    unfold space
    omega
  · have size := h.size
    rw [memberships_eq,levels_length] at size
    rw [Balance.owner_length,Fintype.card_fin,len,retained_card,Balance.stride,space]
    have := Nat.le_mul_of_pos_left U.card (by omega : 0 < ps.length+1)
    rw [Nat.mul_add,Nat.mul_add,Nat.add_mul (ps.length+1) 1 U.card]
    omega
  · rw [Fintype.card_fin,len]
    omega
  simp [hub,source,sink]

theorem answer (g : G.Input b) (h : G.Ready U c nn ps K N) (depth : ps.length ≤ b)
    (ratio : (G.compact U c nn).Ratio (capacityBits b))
    {ε : ℝ} (pos : 0 < ε) (sm : ε ≤ 1) (inv : 1/ε ≤ inverseLimit b) :
    let z := fairAlgorithm H C s t (capacityBits b) (qualityLimit b) (inverseLimit b)
    ScheduledRun H C (LevelOrder.layers parts') (space N ps.length) b s t ∧
      accepts H s t (1+ε) z.1 z.2 = true ∧
      (G.compact U c nn).Fair (hub U source) (hub U sink) (1+ε)
        (z.1.map e.symm.toEmbedding) (z.2 ∘ f.symm) := by
  have controls := ((controls_parts o h).levels e f).reindex (LevelOrder.decode _ (parts').length)
  have ne : s ≠ t := by simp [hub,source,sink]
  have ok := controls.scheduledFair ne g.pos (ratio.coordinates e f) pos sm inv
  exact ⟨scheduled o e f g h depth,(accepts_iff ..).mpr ok,ok.decode e f⟩

end GraphAlgorithms.Congestion.Network.Regional
