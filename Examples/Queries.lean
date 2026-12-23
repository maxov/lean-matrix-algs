import Algorithms.Graph.Queries.Run

/-! A forward and a transpose request use the same random hierarchy.
Their answers satisfy the adjoint identity and the forward result tests
feasibility for the original capacities. -/
noncomputable section
namespace Examples.Queries
open GraphAlgorithms.Congestion GraphAlgorithms.Congestion.Network
open GraphAlgorithms.Congestion.Network.Queries MatrixAlgorithms Matrix
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Network V E) (d : V → ℝ) (y : ℕ → V → ℝ)

attribute [local irreducible] Meets execution Network.Queries.code stage prepare batch serve Network.Queries.answer

def Adjoint (ps : List (V → V)) (cells : Cells) :=
  ∃ (f : Vec (Fintype.card (Row ps))) (t : Vec (Fintype.card V)),
    cells = ordered ps f ++ fieldCells t ∧
    dotProduct (COO.flatten (fun iv : Row ps => y iv.1.val iv.2)) f =
      dotProduct t (COO.flatten d) ∧
    ∀ r : ℝ, 0 ≤ r → G.Passes ps f r → G.Routes d (r * (2^56*(G.autoBits:ℝ)^7))

theorem pair : Meets G [.forward d,.transpose y] (Adjoint G d y) := by
  apply meets
  intro ps _ approx quality
  simp only [answers,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    forward_product,transpose_product]
  refine ⟨_,_,rfl,?_,?_⟩
  · rw [dotProduct_mulVec,mulVec_transpose]
  intro r pos pass
  obtain ⟨f,net,bound⟩ := (approx.operator d pos).2 pass
  exact ⟨f,net,bound.mono (mul_le_mul_of_nonneg_left quality pos)⟩

end Examples.Queries
