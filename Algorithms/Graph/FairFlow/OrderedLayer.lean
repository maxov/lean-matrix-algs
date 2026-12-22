import Algorithms.Graph.FairFlow.AppendLayer
import Algorithms.Matrix.Sparse.NumberedStream

/-! The mathematical update enumerates the diagonal by a finset.
The machine emits that diagonal in regional order instead. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {A W : Finset V} {d : V → ℝ} {xs : List (Shipment V)} {y y' : Position V}

def localIndex (A : Finset V) (v : V) :=
  if hv : v ∈ A then ((regionOrder A).symm ⟨v,hv⟩).val else A.card

theorem localIndex_eq (v : A) :
    localIndex A v = ((physical A).symm (A.equivFin v)).val := by
  simp [localIndex,v.property,physical]

def LocalTransfers (A : Finset V) (xs : List (Shipment V)) :=
  ∀ t ∈ xs, t.1 ∈ A ∧ t.2.1 ∈ A

def diagonalMass (d : V → ℝ) (xs : List (Shipment V)) (u : V) :=
  2*d u - (outgoing xs).1 u - (incoming xs).1 u

def projectionRecords (A : Finset V) (d : V → ℝ) (xs : List (Shipment V)) :=
  let diag := (vertexOrder A).map (fun u => (u,u,diagonalMass d xs u))
  (xs ++ xs.map transposeEntry ++ diag).map (weightedEntry d)

theorem projection_perm (A : Finset V) (d : V → ℝ) (xs : List (Shipment V)) :
    (projectionRecords A d xs).Perm (projectionStream A d xs) :=
  (List.Perm.append_left _ ((vertexOrder_perm A).map
    (fun u => (u,u,diagonalMass d xs u)))).map (weightedEntry d)

theorem LocalTransfers.records (h : LocalTransfers A xs) :
    LocalTransfers A (projectionRecords A d xs) := by
  intro t ht
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp ht
  change u.1 ∈ A ∧ u.2.1 ∈ A
  rcases List.mem_append.mp mem with old | diag
  · rcases List.mem_append.mp old with orig | rev
    · exact h u orig
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp rev
    exact (h x hx).symm
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp diag
  have inside := mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hv)
  exact ⟨inside,inside⟩

def orderedLayer (G : Network V E) (A : Finset V) (d : V → ℝ) (xs : List (Shipment V))
    (size : xs.length ≤ A.card + (live (G.induced A).cap).card) :
    Layer A.card (G.entryLimit A) :=
  ⟨_,by
    apply (COO.stream_length ..).trans
    rw [(projection_perm ..).length_eq]
    simp only [projectionStream,List.length_map,List.length_append,length_toList,entryLimit]
    omega,COO.ofStream A A (projectionRecords A d xs)⟩

theorem orderedLayer_triples (inside : LocalTransfers A xs)
    (size : xs.length ≤ A.card + (live (G.induced A).cap).card) :
    (operator A (orderedLayer G A d xs size)).triples =
      COO.numbered (localIndex A) (localIndex A) (projectionRecords A d xs) :=
  COO.ofStream_numbered _ _ _ _ localIndex_eq localIndex_eq inside.records

theorem orderedLayer_advances (sub : W ⊆ A)
    (size : xs.length ≤ A.card + (live (G.induced A).cap).card)
    (joint : Coupling (masked W d) (completeMatching (masked W d) (shipments xs)))
    (rows : y'.rows = diffuse (masked W d) (completeMatching (masked W d) (shipments xs)) y.rows) :
    Advances A y y' (orderedLayer G A (masked W d) xs size) := by
  intro ε
  rw [rows,projection_diffuse,Layer.eval]
  simp only [orderedLayer,COO.ofStream_perm (projection_perm A (masked W d) xs)]
  exact (stream_product xs sub joint _).symm

end GraphAlgorithms.Congestion.Network.Traversal
