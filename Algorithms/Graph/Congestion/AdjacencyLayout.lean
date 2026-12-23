import Algorithms.Graph.Congestion.Theory.IncidenceOrder
import Algorithms.Structures.Traversal.BuildBuckets

/-! One head word per vertex and two three-cell nodes per input
edge. Both incidences are inserted, including when they share a head. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Incidences
open RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
variable {V E : Type} {n m w a : ℕ} (e : V ≃ Fin n) (order : Fin m ≃ E)

def slot (a : ℕ) (n : ℕ) : E ⊕ E → ℕ
  | .inl i => a+n+6*(order.symm i).val
  | .inr i => a+n+6*(order.symm i).val+3

def row (a : ℕ) (v : V) := a+(e v).val

def limit (a n m : ℕ) := a+n+6*m

theorem space (fit : limit a n m < 2^w) :
    BucketTable.Space w a (limit a n m) (row e a) (slot order a n) := by
  refine ⟨fit,fun _ _ eq => e.injective (Fin.ext (Nat.add_left_cancel eq)),?_,?_,?_,?_⟩
  · intro v; unfold row limit; omega
  · rintro (i|i) <;> simp only [slot,limit] <;> omega
  · rintro v (i|i) <;> simp only [row,slot] <;> omega
  rintro (i|i) (j|j) ne
  all_goals
    simp only [slot]
    by_cases h : (order.symm i).val = (order.symm j).val
    · have := order.symm.injective (Fin.ext h)
      subst j
      first | exact (ne rfl).elim | omega
    omega

end GraphAlgorithms.Congestion.Network.Incidences
