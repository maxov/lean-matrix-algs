import Algorithms.Graph.Basic.Theory
import Algorithms.Graph.Congestion.Theory.Flow
import Algorithms.Matrix.Sparse.Theory.Groups

/-! View an arbitrary finite network as an edge array. The two
incidence actions agree with the native orientation even for loops. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Matrix
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

variable {m : ℕ}

/-- Store the edges in a prescribed order, for example after filtering. -/
def indexedBy (e : Fin m ≃ E) : Graph (Fintype.card V) m where
  src i := Fintype.equivFin V (G.src (e i))
  dst i := Fintype.equivFin V (G.dst (e i))
  weight i := G.cap (e i)
  nonneg _ := G.nonneg _

omit [Fintype E] in
theorem indexedBy_gradient (e : Fin m ≃ E) (p : V → ℝ) :
    (G.indexedBy e).incidence *ᵥ COO.flatten p = fun i => p (G.src (e i))-p (G.dst (e i)) := by
  funext i
  rw [Graph.incidence_apply]
  simp [indexedBy]

theorem indexedBy_net [DecidableEq V] (e : Fin m ≃ E) (f : E → ℝ) :
    (G.indexedBy e).incidenceᵀ *ᵥ (f ∘ e) = COO.flatten (G.net f) := by
  funext j
  obtain ⟨v,rfl⟩ := (Fintype.equivFin V).surjective j
  rw [COO.flatten_at,net,mulVec,dotProduct,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp [Graph.incidence,indexedBy,column,eq_comm]

def indexed : Graph (Fintype.card V) (Fintype.card E) :=
  G.indexedBy (Fintype.equivFin E).symm

theorem indexed_gradient (p : V → ℝ) :
    G.indexed.incidence *ᵥ COO.flatten p = COO.flatten (fun e => p (G.src e)-p (G.dst e)) :=
  G.indexedBy_gradient _ p

theorem indexed_net [DecidableEq V] (f : E → ℝ) :
    G.indexed.incidenceᵀ *ᵥ COO.flatten f = COO.flatten (G.net f) :=
  G.indexedBy_net _ f

end GraphAlgorithms.Congestion.Network
