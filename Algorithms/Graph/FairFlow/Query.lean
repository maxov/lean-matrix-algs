import Algorithms.Graph.FairFlow.BuildLoaded

/-! Owner labels independent of the choice of terminals. A single indexed
write turns the first level into the singleton of the source. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.COO Indexed.Boundary
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

variable {V I J E : Type} [Fintype I]
    {C : I → Finset V} (o : Layered C J) (u : V)

/-- The owner of an ordinary membership is numbered after the source singleton. -/
def ordinaryOwner (j : J) (v : V) :=
  (o.owner j v).map fun i => (rowOrder I).symm (some i)

theorem cost_owner (j : J) (v : V) :
    (costLayers C u o).owner (some j) v = ordinaryOwner o j v := by
  apply Option.ext
  intro r
  rw [Layered.lookup,ordinaryOwner,Option.map_eq_some_iff]
  change (Option.map o.level (rowOrder I r) = some j ∧ v ∈ seedCandidate C u (rowOrder I r)) ↔ _
  simp only [Equiv.symm_apply_eq,o.lookup]
  cases rowOrder I r <;> simp [seedCandidate,eq_comm]

variable [DecidableEq V]

theorem singleton_owner (v : V) :
    (costLayers C u o).owner none v =
      if v = u then some ((rowOrder I).symm none) else none := by
  apply Option.ext
  intro r
  rw [Layered.lookup]
  change (Option.map o.level (rowOrder I r) = none ∧ v ∈ seedCandidate C u (rowOrder I r)) ↔ _
  split <;> (try simp only [Option.some.injEq,Equiv.symm_apply_eq]) <;>
    cases rowOrder I r <;> simp_all [seedCandidate]

variable [Fintype V] [Fintype J] [Fintype E]

def queryOwners :=
  (fun _ : Fin (Fintype.card V) => (none : Option (Fin (Fintype.card (Option I))))) ::
    (Finset.univ : Finset J).toList.reverse.map fun j => ordinaryOwner o j ∘ (Fintype.equivFin V).symm

def queryCells := (queryOwners o).flatMap Indexed.Boundary.labels

omit [DecidableEq V] in
theorem query_length :
    (queryCells o).length = (Fintype.card J+1)*(Fintype.card V+1) := by
  rw [queryCells,Record.cells_length Indexed.Boundary.labels labels_length]
  simp [queryOwners]

theorem install_source :
    (queryCells o).set (Fintype.equivFin V u).val (.inl 0) = ownerCells C u o := by
  simp only [ownerCells,seedOwners,Layered.ownerList,options,List.map_cons,List.map_map,
    Function.comp_def,queryCells,queryOwners,List.flatMap_cons,cost_owner,singleton_owner]
  rw [List.set_append_left _ _ (by rw [labels_length]; omega)]
  apply congrArg (· ++ _)
  unfold Indexed.Boundary.labels
  rw [List.set_append_left _ _ (by rw [List.length_ofFn]; omega)]
  apply congrArg (· ++ _)
  apply List.ext_getElem
  · simp
  intro j hj h
  rw [List.getElem_set,List.getElem_ofFn,List.getElem_ofFn]
  have zero : ((rowOrder I).symm none).val = 0 := (rowOrder_zero _).mp (Equiv.apply_symm_apply _ _)
  simp only [Equiv.symm_apply_eq,Fin.ext_iff]
  split <;> simp_all [key,eq_comm]

variable {o u} {v : V} {a w : ℕ} {s : Machine} {G : Network V E}

def install : Workspace.Program := setAt 32 32 0 1

theorem install_spec (ready : Workspace.Ready w a s)
    (idx : Packed a s 0 (keys (terminals u v))) (owners : Packed a s 1 (queryCells o))
    (graph : Packed a s 2 G.indexed.cells) :
    ∃ t, ExecWithin w install s t 8 ∧ Resident G C o u v a t ∧ Changed a s t 1 := by
  have len : Fintype.card V ≤ (queryCells o).length := by
    rw [query_length,Nat.succ_mul]
    omega
  obtain ⟨t,run,labels,frame⟩ := setAt_packed (k := 0) ready idx owners len ready.zero 32
  rw [ready.zero] at labels
  change Packed a t 1 ((queryCells o).set (Fintype.equivFin V u).val (.inl 0)) at labels
  rw [install_source] at labels
  exact ⟨t,run,⟨frame.packed idx (by decide),labels,frame.packed graph (by decide)⟩,frame⟩

end GraphAlgorithms.Congestion.Network.Balance
