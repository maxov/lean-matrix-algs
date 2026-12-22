import Algorithms.Graph.FairFlow.Theory.Unscaled
import Algorithms.Matrix.Sparse.Theory.OwnerScan

/-! Generate both sparse patterns from the owners of the seed rows.
The additional singleton belongs only to the seed matrix. Each other
membership contributes one entry for each sign. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.COO
variable {I V L : Type} [Fintype I] [Fintype V] [Fintype L]
  {C : I → Finset V} (o : Layered C L) (u : V)

/-- Place the terminal singleton first. The remaining levels can be shared
by every query on the same family. -/
def seedOwners := (costLayers C u o).ownerList (Fintype.equivFin V).symm (options L)

theorem seedOwners_length : (seedOwners o u).length = Fintype.card L + 1 := by
  simp [seedOwners,Layered.ownerList,options]

def seedPositions := (seedOwners o u).flatMap Layered.coordinates

theorem seedPositions_perm :
    (seedPositions o u).Perm ((costLayers C u o).scan (Fintype.equivFin V).symm) :=
  (costLayers C u o).scan_perm _ options_perm

theorem seedPositions_order :
    ∃ π : Equiv.Perm (Fin (Fintype.card ((i : Option I) × ↥(seedRow C u i)))),
      seedPositions o u = List.ofFn ((seedTable C u).positions ∘ π) := by
  have perm := seedPositions_perm o u
  apply COO.system_order _ _ (perm.nodup_iff.mpr (Layered.scan_nodup _ _))
  intro i v
  rw [perm.mem_iff,Layered.mem_scan,Equiv.symm_apply_apply]
  rfl

def signedEntry (x : (Fin (Fintype.card (Option I)) × Fin (Fintype.card V)) × Bool) :=
  (rowOrder I x.1.1).map (fun i => (signedOrder I (i,x.2),x.1.2))

def signedPositions := ((seedPositions o u) ×ˢ [false,true]).filterMap (signedEntry (I := I) (V := V))

theorem signedPositions_nodup : (signedPositions o u).Nodup := by
  apply List.Nodup.filterMap _ (((seedPositions_perm o u).nodup_iff.mpr (Layered.scan_nodup _ _)).product (by decide))
  rintro ⟨⟨i,v⟩,b⟩ ⟨⟨j,w⟩,c⟩ x h g
  simp only [Option.mem_def,signedEntry,Option.map_eq_some_iff] at h g
  obtain ⟨a,p,rfl⟩ := h
  obtain ⟨d,q,eq⟩ := g
  simp only [Prod.mk.injEq,Equiv.apply_eq_iff_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  rw [(rowOrder I).injective (p.trans q.symm)]

theorem signedPositions_mem (i : I × Bool) (v : V) :
    (signedOrder I i,Fintype.equivFin _ v) ∈ signedPositions o u ↔ v ∈ C i.1 := by
  rw [signedPositions,List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨j,l⟩,b⟩,m,h⟩
    obtain ⟨p,_⟩ := List.mem_product.mp m
    simp only [signedEntry,Option.map_eq_some_iff,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
    obtain ⟨a,e,rfl,rfl⟩ := h
    rw [(seedPositions_perm o u).mem_iff,Layered.mem_scan,Equiv.symm_apply_apply] at p
    change v ∈ seedCandidate C u (rowOrder I j) at p
    rw [e] at p
    exact p
  rintro h
  rcases i with ⟨i,b⟩
  refine ⟨(((rowOrder I).symm (some i),Fintype.equivFin V v),b),List.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · rw [(seedPositions_perm o u).mem_iff,Layered.mem_scan,Equiv.symm_apply_apply]
    change v ∈ seedCandidate C u (rowOrder I ((rowOrder I).symm (some i)))
    rw [Equiv.apply_symm_apply]
    exact h
  · cases b <;> simp
  simp [signedEntry]

theorem signedPositions_order :
    ∃ π : Equiv.Perm (Fin (Fintype.card ((j : I × Bool) × ↥(C j.1)))),
      signedPositions o u = List.ofFn ((unscaled C).positions ∘ π) :=
  COO.systemIn_order _ _ (signedOrder I) (signedPositions_nodup o u) (signedPositions_mem o u)

end GraphAlgorithms.Congestion.Network
