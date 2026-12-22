import Algorithms.Graph.Congestion.Theory.RegionOrder
import Algorithms.Graph.FairFlow.Theory.EdgeOrder
import Algorithms.Graph.FairFlow.Theory.LocalLevels
import Algorithms.Graph.FairFlow.Theory.NumberLevels
import Algorithms.Graph.FairFlow.Theory.Ratios

/-! The hierarchy calls the fair algorithm in the same coordinates as
the regional arrays. Repeated parts retain a separate test at each level.
The solver may break ties using its physical enumeration. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    (G : Network V E) (b : ℕ) (ps : List (V → V)) (U : Finset V)
    (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ U → 0 ≤ c i v)

def qualityLimit (b : ℕ) := 2^130*b^12
def inverseLimit (b : ℕ) := 2^38*b^4

namespace Regional
open Traversal
variable {U} {k : ℕ} (o : Fin k ≃ ↥U) (e : Equiv.Perm ↥(retained U))
    (f : Equiv.Perm ↥(live (G.attach U c nn).cap))

def solve :=
  let H := ((G.compact U c nn).mapVertices e).reindex f
  let C := LevelOrder.tests (numberLevels e (parts o ps))
  H.fairAlgorithm C (e (hub U source)) (e (hub U sink))
    (capacityBits b) (qualityLimit b) (inverseLimit b)

def vertices (U : Finset V) := (orderPerm (nodeOrder (regionOrder U))).symm

def arcs := orderPerm (edgeOrder G (Fintype.equivFin E).symm (regionOrder U) c nn)

end Regional

open Regional Traversal in
def propose :=
  let e := vertices U
  let f := arcs G c nn
  let z := solve G b ps c nn (regionOrder U) e f
  (z.1.map e.symm.toEmbedding,z.2 ∘ f.symm)

variable {G b ps U c nn} {ε : ℝ} {N : ℕ}

theorem Controls.scheduledFair {I : Type} [Fintype I] {C : I → Finset V} {s t : V}
    (h : G.Controls C (oracleQuality b (confidence b b))) (ne : s ≠ t)
    (pos : 0 < b) (ratio : G.Ratio (capacityBits b))
    (he : 0 < ε) (sm : ε ≤ 1) (inv : 1/ε ≤ inverseLimit b) :
    let z := G.fairAlgorithm C s t (capacityBits b) (qualityLimit b) (inverseLimit b)
    G.Fair s t (1+ε) z.1 z.2 := by
  have xp : 0 < qualityLimit b := by unfold qualityLimit; positivity
  have yp : 0 < inverseLimit b := by unfold inverseLimit; positivity
  have qual : oracleQuality b (confidence b b) ≤ qualityLimit b := by
    simpa only [qualityLimit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (oracle_parameters pos).1
  exact h.fairAlgorithm ne ratio xp qual yp he sm inv

namespace Regional

theorem fair {k : ℕ} (o : Fin k ≃ ↥U) (e : Equiv.Perm ↥(retained U))
    (f : Equiv.Perm ↥(live (G.attach U c nn).cap))
    (h : G.Ready U c nn ps (oracleQuality b (confidence b b)) N)
    (pos : 0 < b) (ratio : (G.compact U c nn).Ratio (capacityBits b))
    (he : 0 < ε) (sm : ε ≤ 1) (inv : 1/ε ≤ inverseLimit b) :
    let z := solve G b ps c nn o e f
    (((G.compact U c nn).mapVertices e).reindex f).Fair
      (e (hub U source)) (e (hub U sink)) (1+ε) z.1 z.2 := by
  have controls := ((controls_parts o h).levels e f).reindex
    (LevelOrder.decode _ (numberLevels e (parts o ps)).length)
  have ne : e (hub U source) ≠ e (hub U sink) := by simp [hub,source,sink]
  exact controls.scheduledFair ne pos (ratio.coordinates e f) he sm inv

end Regional
end GraphAlgorithms.Congestion.Network
