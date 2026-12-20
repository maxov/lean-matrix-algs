import GraphAlgorithms.Banked.Graph
import RealRAM.Interfaces

namespace RealRAM
open Matrix
noncomputable section

structure Network where
  n : ℕ
  m : ℕ
  G : Graph n m

/-- Range-compatible Laplacian solve at a requested relative accuracy.
Every solution representative is covered, without pinning any vertex. -/
def laplacianSolve : Problem where
  Data := Network
  Query d := ℝ × Vec d.n
  Output d := Vec d.n
  admissible _ := True
  valid d q := accuracy q.1 ∧ ∃ z, d.G.lap *ᵥ z = q.2
  correct d q x := ∀ z, d.G.lap *ᵥ z = q.2 →
    d.G.seminorm (x-z) ≤ q.1 * d.G.seminorm z

/-- The edge budget is a parameter of the contract. A client must choose
one for which the service can actually be implemented. -/
def sparsify (cap : Network → ℝ → ℕ) : Problem where
  Data := Network
  Query _ := ℝ
  Output d := Σ m, Graph d.n m
  admissible _ := True
  valid _ := accuracy
  correct d ε H := H.1 ≤ cap d ε ∧ ∀ x,
    (1-ε) * d.G.energy x ≤ H.2.energy x ∧ H.2.energy x ≤ (1+ε) * d.G.energy x

end
end RealRAM
