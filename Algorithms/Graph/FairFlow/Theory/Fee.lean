import Algorithms.Graph.FairFlow.Theory.Proposal
import Algorithms.Graph.FairFlow.Theory.BoundaryCost
import Algorithms.Graph.FairFlow.Theory.Bill
import Algorithms.Graph.Congestion.Theory.Pricing

/-! The meter follows the compact calls. Each fee includes the
boundary scans, weight normalization, solver, validation of the cut and flow, output encoding and halt. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (b : ℕ)

def scheduledRate :=
  let L := capacityBits b
  let Y := inverseLimit b
  4 * (buildRate b + solverRate (fairWidth b) (iterations L (qualityLimit b) Y) L (stages L Y))

open Regional Traversal
variable [DecidableEq E]

def scheduledFee : FairFee V := fun ps U c _ =>
  if nn : ∀ i v, v ∈ U → 0 ≤ c i v then
    let H := ((G.compact U c nn).mapVertices (vertices U)).reindex (arcs G c nn)
    let rows := numberLevels (vertices U) (parts (regionOrder U) ps)
    let L := capacityBits b
    let Y := inverseLimit b
    let T := iterations L (qualityLimit b) Y
    let C := LevelOrder.tests rows
    H.buildCost C b + H.fairCost C T L (stages L Y)
  else 0

variable {G b}

theorem Input.scheduledPrice (g : G.Input b) :
    G.Priced b (confidence b b) (G.scheduledFee b) (scheduledRate b) := by
  intro ps U c nn N δ ready len count size _ _
  have room : 16*space N ps.length < 2^fairWidth b := by
    have := g.room_with_hubs univ
    unfold space
    omega
  let rows := numberLevels (vertices U) (parts (regionOrder U) ps)
  have h := ((dimensions (regionOrder U) ready).levels (vertices U) (arcs G c nn)).reindex
    (LevelOrder.decode _ rows.length)
  unfold scheduledFee scheduledRate
  rw [dite_eq_left nn]
  rw [Nat.mul_comm 4, Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left _ (show space N ps.length ≤ 4*N by unfold space; omega))
  rw [Nat.add_mul]
  exact Nat.add_le_add (h.buildCost b) (h.fairCost _ room _ _)

end GraphAlgorithms.Congestion.Network
