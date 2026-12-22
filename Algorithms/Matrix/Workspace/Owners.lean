import Algorithms.Matrix.Sparse.Theory.OwnerScan
import Algorithms.Matrix.Workspace.Sparse

/-! Construct the three arrays for a sparse set system directly
in the order of the owner scan. Each row has one weight. -/
noncomputable section
namespace MatrixAlgorithms.Workspace
open COO
variable {a m n : ℕ} {s : Machine} {i : Page}

def coordinateCells (xs : List (Fin m × Fin n)) (w : Fin m → ℝ) : Cells :=
  let k := Sum.inl (β := ℝ) xs.length
  (k :: xs.map (fun p => .inl p.1.val)) ++
    ((k :: xs.map (fun p => .inl p.2.val)) ++ (k :: xs.map (fun p => .inr (w p.1))))

variable {I V L : Type} [Fintype I] [Fintype V] [Fintype L]
  {S : I → Finset V} {w : I → ℝ}

omit [Fintype L] in
theorem coordinateCells_systemIn (e : I ≃ Fin (Fintype.card I))
    (π : Equiv.Perm (Fin (Fintype.card ((i : I) × ↥(S i))))) :
    coordinateCells (List.ofFn ((systemIn S w e).positions ∘ π)) (w ∘ e.symm) =
      triplesEnc.encode ((systemIn S w e).retain π).triples := by
  let A := (systemIn S w e).retain π
  change _ = indexEnc.encode (indices A.row) ++ (indexEnc.encode (indices A.col) ++
    vectorEnc.encode (List.ofFn A.value))
  rw [index_cells,index_cells,vector_cells]
  simp only [coordinateCells,List.length_ofFn,List.map_ofFn]
  have weights : (fun j => w (e.symm (A.row j))) = A.value := by
    funext j
    simp [A,retain,systemIn,system,entries,flatten]
  rw [← weights]
  rfl

omit [Fintype L] in
theorem coordinateCells_system (π : Equiv.Perm (Fin (Fintype.card ((i : I) × ↥(S i))))) :
    coordinateCells (List.ofFn ((system S w).positions ∘ π)) (flatten w) =
      triplesEnc.encode ((system S w).retain π).triples :=
  coordinateCells_systemIn (S := S) (w := w) (Fintype.equivFin I) π

omit [Fintype L] in
theorem SparsePage.ofCoordinates
    {xs : List (Fin (Fintype.card I) × Fin (Fintype.card V))}
    (nd : xs.Nodup) (mem : ∀ j v, (Fintype.equivFin I j,Fintype.equivFin V v) ∈ xs ↔ v ∈ S j)
    (h : Packed a s i (coordinateCells xs (flatten w))) : SparsePage a s i (system S w) := by
  obtain ⟨π,rfl⟩ := COO.system_order S w nd mem
  rw [coordinateCells_system] at h
  exact .reordered π h

theorem SparsePage.ofOwners {C : Fin (Fintype.card I) → Finset V} (o : Layered C L)
    (h : Packed a s i (coordinateCells (o.scan (Fintype.equivFin V).symm) (flatten w))) :
    SparsePage a s i (system (C ∘ Fintype.equivFin I) w) := by
  obtain ⟨π,eq⟩ := o.system_order w
  rw [eq,coordinateCells_system] at h
  exact .reordered π h

end MatrixAlgorithms.Workspace
