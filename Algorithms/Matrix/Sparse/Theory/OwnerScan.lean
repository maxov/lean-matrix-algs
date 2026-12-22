import Algorithms.Foundations.Sequence.Permutation
import Algorithms.Matrix.Sparse.Theory.Entries
import Algorithms.Matrix.Sparse.Theory.Layered

/-! Enumerate memberships by scanning the owner arrays once. Missing
owners emit no entry. Empty levels and empty vertex sets are allowed. -/
noncomputable section
namespace MatrixAlgorithms.COO
variable {I V : Type} [Fintype I] [Fintype V] (S : I → Finset V) (w : I → ℝ)

def positions {m n z : ℕ} (A : COO m n z) (i : Fin z) := (A.row i,A.col i)

variable (e : I ≃ Fin (Fintype.card I))

theorem systemIn_positions_injective : Function.Injective (systemIn S w e).positions := by
  intro x y h
  apply (Fintype.equivFin ((i : I) × ↥(S i))).symm.injective
  simp only [positions,systemIn,system,entries,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  exact Sigma.subtype_ext h.1 h.2

theorem systemIn_order {xs : List (Fin (Fintype.card I) × Fin (Fintype.card V))}
    (nd : xs.Nodup) (mem : ∀ i v, (e i,Fintype.equivFin V v) ∈ xs ↔ v ∈ S i) :
    ∃ π : Equiv.Perm (Fin (Fintype.card ((i : I) × ↥(S i)))),
      xs = List.ofFn ((systemIn S w e).positions ∘ π) := by
  apply RAMLib.Sequence.ofFn_permutation nd (systemIn_positions_injective S w e)
  rintro ⟨i,v⟩
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := (Fintype.equivFin V).surjective v
  rw [mem]
  let order := Fintype.equivFin ((i : I) × ↥(S i))
  let point (x : (i : I) × ↥(S i)) := (e x.1,Fintype.equivFin V x.2.val)
  change _ ↔ ∃ k, point (order.symm k) = _
  constructor
  · intro h
    exact ⟨order ⟨i,v,h⟩,by rw [order.symm_apply_apply]⟩
  rintro ⟨k,h⟩
  obtain ⟨⟨j,u⟩,rfl⟩ := order.surjective k
  rw [order.symm_apply_apply] at h
  simp only [point,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact u.property

theorem system_positions_injective : Function.Injective (system S w).positions :=
  systemIn_positions_injective S w (Fintype.equivFin I)

theorem system_order {xs : List (Fin (Fintype.card I) × Fin (Fintype.card V))}
    (nd : xs.Nodup) (mem : ∀ i v, (Fintype.equivFin I i,Fintype.equivFin V v) ∈ xs ↔ v ∈ S i) :
    ∃ π : Equiv.Perm (Fin (Fintype.card ((i : I) × ↥(S i)))),
      xs = List.ofFn ((system S w).positions ∘ π) :=
  systemIn_order S w (Fintype.equivFin I) nd mem

end MatrixAlgorithms.COO

namespace MatrixAlgorithms.COO.Layered
open Finset
variable {V I L : Type} {m : ℕ} {C : I → Finset V}

def coordinates (owner : Fin m → Option I) : List (I × Fin m) :=
  (List.finRange m).filterMap fun j => (owner j).map (·,j)

theorem mem_coordinates (owner : Fin m → Option I) (i : I) (j : Fin m) :
    (i,j) ∈ coordinates owner ↔ owner j = some i := by
  simp [coordinates,Option.map_eq_some_iff]

theorem coordinates_nodup (owner : Fin m → Option I) :
    (coordinates owner).Nodup := by
  apply List.Nodup.filterMap _ (List.nodup_finRange m)
  intro j k x h g
  simp only [Option.mem_def,Option.map_eq_some_iff] at h g
  obtain ⟨a,_,rfl⟩ := h
  obtain ⟨b,_,eq⟩ := g
  exact (congrArg Prod.snd eq).symm

variable [Fintype L] (a : Layered C L) (e : Fin m ≃ V)

/-- The level order can be chosen to match the order in memory. -/
def ownerList (ls : List L) := ls.map (fun l => a.owner l ∘ e)

def scan := (a.ownerList e (univ : Finset L).toList).flatMap coordinates

theorem ownerList_perm {ls : List L} (h : ls.Perm (univ : Finset L).toList) :
    (a.ownerList e ls).Perm (a.ownerList e (univ : Finset L).toList) :=
  h.map _

theorem scan_perm {ls : List L} (h : ls.Perm (univ : Finset L).toList) :
    ((a.ownerList e ls).flatMap coordinates).Perm (a.scan e) :=
  (a.ownerList_perm e h).flatMap_right _

theorem mem_scan (i : I) (j : Fin m) : (i,j) ∈ scan a e ↔ e j ∈ C i := by
  simp [scan,ownerList,List.mem_flatMap,mem_coordinates,a.lookup]

theorem scan_nodup : (a.scan e).Nodup := by
  rw [scan,ownerList,List.nodup_flatMap,List.pairwise_map]
  refine ⟨fun _ _ => coordinates_nodup _,(nodup_toList _).imp ?_⟩
  intro l k ne
  apply List.disjoint_left.mpr
  rintro ⟨i,j⟩ h g
  rw [mem_coordinates,Function.comp_apply,a.lookup] at h g
  exact ne (h.1.symm.trans g.1)

end MatrixAlgorithms.COO.Layered

namespace MatrixAlgorithms.COO
variable {I L V : Type} [Fintype I] [Fintype V] [Fintype L]

theorem Layered.system_order {C : Fin (Fintype.card I) → Finset V} (a : Layered C L) (w : I → ℝ) :
    let S := C ∘ Fintype.equivFin I
    ∃ π : Equiv.Perm (Fin (Fintype.card ((i : I) × ↥(S i)))),
      a.scan (Fintype.equivFin V).symm = List.ofFn ((system S w).positions ∘ π) := by
  apply COO.system_order _ _ (a.scan_nodup _)
  intro i v
  rw [mem_scan,Equiv.symm_apply_apply]
  rfl

end MatrixAlgorithms.COO
