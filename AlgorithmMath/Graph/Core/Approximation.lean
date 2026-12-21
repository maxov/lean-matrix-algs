import AlgorithmMath.Graph.Core.Basic

/-! Accuracy predicates for singular Laplacian systems and spectral sparsification. -/
namespace GraphAlgorithms.Graph
open MatrixAlgorithms (Vec)
open Matrix
noncomputable section

variable {n m q : ℕ} (G : Graph n m)

def Relative (b y : Vec n) (ε : ℝ) : Prop :=
  ∀ z, G.lap *ᵥ z = b → G.seminorm (y-z) ≤ ε * G.seminorm z

theorem relative_of_exact {b y : Vec n} (sol : G.lap *ᵥ y = b)
    {ε : ℝ} (nn : 0 ≤ ε) : G.Relative b y ε := by
  intro z hz
  have eq : G.seminorm (y-z) = 0 := by
    simp [seminorm,energy,mulVec_sub,sol,hz]
  rw [eq]
  exact mul_nonneg nn (Real.sqrt_nonneg _)

def Sparsifies (H : Graph n q) (cap : ℕ) (ε : ℝ) : Prop :=
  q ≤ cap ∧ ∀ x, (1-ε)*G.energy x ≤ H.energy x ∧ H.energy x ≤ (1+ε)*G.energy x

theorem sparsifies_of_exact {H : Graph n q} (same : ∀ x, H.energy x = G.energy x)
    {cap : ℕ} (size : q ≤ cap) {ε : ℝ} (nn : 0 ≤ ε) : G.Sparsifies H cap ε := by
  refine ⟨size,fun x => ?_⟩
  rw [same]
  have := mul_nonneg nn (G.energy_nonneg x)
  constructor <;> linarith

end
end GraphAlgorithms.Graph
