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
  buildRate b + solverRate (fairWidth b) (iterations L (qualityLimit b) Y) L (stages L Y)

def scheduledFee : FairFee V := fun ps U c _ =>
  if nn : ∀ i v, v ∈ U → 0 ≤ c i v then
    let H := G.compact U c nn
    let F := family U (levels id ps)
    let L := capacityBits b
    let Y := inverseLimit b
    let T := iterations L (qualityLimit b) Y
    let C := fun i : ↥F => i.val
    H.buildCost C b + H.fairCost C T L (stages L Y)
  else 0

variable {G b}

theorem Input.scheduledPrice (g : G.Input b) :
    G.Priced b (confidence b b) (G.scheduledFee b) (scheduledRate b) := by
  intro ps U c nn N δ ready size _ _
  have room := (Nat.mul_le_mul_left 16 size).trans_lt (g.room univ)
  have h := ready.dimensions
  unfold scheduledFee scheduledRate
  rw [dite_eq_left nn]
  rw [Nat.add_mul]
  exact Nat.add_le_add (h.buildCost b) (h.fairCost _ room _ _)

end GraphAlgorithms.Congestion.Network
