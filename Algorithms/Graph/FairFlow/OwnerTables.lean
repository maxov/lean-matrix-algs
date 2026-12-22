import Algorithms.Graph.FairFlow.Theory.OwnerPattern
import Algorithms.Graph.FairFlow.BuildTests
import Algorithms.Matrix.Workspace.Owners

/-! Use the same owner scan for the seed page, the signed matrix
and the indices used to gather the denominators. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.COO MatrixAlgorithms.Workspace
variable {I V J : Type} [Fintype I] [Fintype V] [Fintype J]
  {C : I → Finset V} (o : Layered C J) (u : V)

def seedCells := coordinateCells (seedPositions o u) (fun _ => 1)

def signedCells := coordinateCells (signedPositions o u)
  (signedVector (fun i : I × Bool => signOf i.2 / 2))

def seedIndex (i : Fin (Fintype.card (I × Bool))) :=
  (rowOrder I).symm (some ((signedOrder I).symm i).1)

def costCells : Cells :=
  (signedPositions o u).map fun p => .inl (seedIndex (I := I) p.1).val

theorem seedCells_eq :
    ∃ π : Equiv.Perm (Fin (Fintype.card ((i : Option I) × ↥(seedRow C u i)))),
      seedCells o u = triples ((seedTable C u).retain π) := by
  obtain ⟨π,eq⟩ := seedPositions_order o u
  refine ⟨π,?_⟩
  rw [seedCells,eq]
  exact coordinateCells_system (S := seedRow C u) (w := fun _ => 1) π

theorem signedCells_eq :
    ∃ π : Equiv.Perm (Fin (nz C)), signedCells o u = triples ((unscaled C).retain π) ∧
      costCells o u = keys (costIndex C ∘ π) := by
  obtain ⟨π,eq⟩ := signedPositions_order o u
  refine ⟨π,?_,?_⟩
  · rw [signedCells,eq]
    exact coordinateCells_systemIn (S := fun j : I × Bool => C j.1)
      (w := fun j => signOf j.2 / 2) (signedOrder I) π
  rw [costCells,eq,List.map_ofFn]
  unfold keys
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,seedIndex,positions,unscaled,systemIn,system,COO.entries,Equiv.symm_apply_apply,costIndex]
  rfl

theorem seed_page {a : ℕ} {s : Machine} (h : Packed a s 5 (seedCells o u)) :
    SparsePage a s 5 (seedTable C u) := by
  obtain ⟨π,eq⟩ := seedCells_eq o u
  rw [eq] at h
  exact .reordered π h

end GraphAlgorithms.Congestion.Network.Balance
