import Algorithms.Matrix.Sparse.Theory.NonnegativeStream
import Algorithms.Graph.Congestion.Theory.StreamLayer

/-! Restricting a sparse shipment stream to the matching region is
sound even if the stream contains zero entries or cancellations. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Network V E} {A U L : Finset V} {xs : List (Shipment V)} {d : V → ℝ} {k : ℝ}

omit [Fintype V] in
theorem shipments_restrict (support : ∀ u v, shipments xs u v ≠ 0 → u ∈ A ∧ v ∈ A) :
    shipments (COO.restrictStream A A xs) = shipments xs := by
  funext u v
  by_cases h : u ∈ A ∧ v ∈ A
  · rw [← shipment_total,← shipment_total,COO.total_restrict A A xs h.1 h.2]
  rw [not_not.mp (mt (support u v) h),← shipment_total,COO.total]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hx,hy⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  apply ite_eq_right
  rintro ⟨rfl,rfl⟩
  exact h ⟨hx,hy⟩

theorem Matching.shipment_support
    (h : G.Matching (shipments xs) (leftMass U L d) (masked (U \ L) d) k)
    (sub : U ⊆ A) (nd : ∀ v, 0 ≤ d v) :
    ∀ u v, shipments xs u v ≠ 0 → u ∈ A ∧ v ∈ A := by
  obtain ⟨joint,le,_⟩ := h.coupling nd
  intro u v nz
  exact coupling_support joint sub (u := u) (v := v)
    ((lt_of_lt_of_le (lt_of_le_of_ne (h.pos u v) (Ne.symm nz)) (le u v)).ne')

theorem Matching.local_shipments
    (h : G.Matching (shipments xs) (leftMass U L d) (masked (U \ L) d) k)
    (sub : U ⊆ A) (nd : ∀ v, 0 ≤ d v) :
    shipments (COO.restrictStream A A xs) = shipments xs := by
  exact shipments_restrict (h.shipment_support sub nd)

theorem Matching.local_entries
    (h : G.Matching (shipments xs) (leftMass U L d) (masked (U \ L) d) k)
    (sub : U ⊆ A) (nd : ∀ v, 0 ≤ d v)
    (pos : ∀ e ∈ xs, 0 < e.2.2) :
    ∀ e ∈ xs, e.1 ∈ A ∧ e.2.1 ∈ A := by
  apply (COO.positive_support pos).mp
  intro u v nz
  rw [shipment_total] at nz
  exact h.shipment_support sub nd u v nz

end GraphAlgorithms.Congestion.Network
