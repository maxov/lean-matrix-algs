import Algorithms.Graph.FairFlow.Theory.NodeOrder
import Algorithms.Graph.FairFlow.SplitColumn
import Algorithms.Matrix.Vector.AffineRows

/-! All three star capacities of a game call have the same weighted
affine form. The selected side is contained in the active set. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms Kernel.WeightedAffine Finset
variable {V E : Type} [DecidableEq V] {W L : Finset V}

theorem gameSide_subset (W : Finset V) (d p : V → ℝ) : gameSide W d p ⊆ W := by
  unfold gameSide splitMeter
  dsimp only
  split <;> exact filter_subset _ _

abbrev spokeIndex := Regional.hubIndex

def spokeForms (ε φ : ℚ) : List Form :=
  [⟨0,0,ε*φ/2⟩,⟨0,φ,ε*φ⟩,⟨12*φ,-(12*φ),0⟩]

variable [Fintype E] (G : Network V E) (P : V → V) (A : Finset V)

theorem spoke_eval (ε φ : ℚ) (sub : L ⊆ W) (i : Option Bool) (v : V) :
    ((spokeForms ε φ).get (spokeIndex i)).eval (if v ∈ W then 1 else 0)
      (if v ∈ L then 1 else 0) (G.rootWeight P A v) = G.gameSpokes P A W L ε φ i v := by
  by_cases h : v ∈ L
  · have hw := sub h
    rcases i with _|(_|_) <;> simp [spokeForms,spokeIndex,Regional.hubIndex,Form.eval,h,hw,gameSpokes,spokes,masked]
    ring
  rcases i with _|(_|_) <;> by_cases hw : v ∈ W <;>
    simp [spokeForms,spokeIndex,Regional.hubIndex,Form.eval,h,hw,gameSpokes,spokes,masked]

def roundTolerance (b : ℕ) : ℚ := 1/(18*(gameRounds b (confidence b b) : ℚ)^2)
def roundConductance (b : ℕ) : ℚ := 1/(192*(depth b : ℚ))

theorem roundTolerance_eq (b : ℕ) :
    (roundTolerance b : ℝ) = tolerance (gameRounds b (confidence b b)) := by
  simp [roundTolerance,tolerance]

theorem roundConductance_eq (b : ℕ) : (roundConductance b : ℝ) = conductance b := by
  simp [roundConductance,conductance]

end GraphAlgorithms.Congestion.Network.Traversal
