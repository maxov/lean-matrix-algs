import Algorithms.Graph.FairFlow.EmitSource
import Algorithms.Graph.Congestion.ScanEdges
import Algorithms.Structures.Traversal.BucketTransform

/-! Visit each incidence exactly once, appending at most one
record per node. The directory and local numbering are read-only. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {order : Fin m ≃ E} {v : V}
local notation "pool" => Incidences.limit a N m

structure EdgeRow (U : Finset V) (a q : ℕ) (v : V) (s : D) : Prop extends Mapping U q s where
  nil : s.regs 0 = .inl 0
  two : s.regs 6 = .inl 2
  nodes : s.regs 16 = .inl (a+Fintype.card V)
  row : s.regs 2 = .inl (localIndex U v)

def emitBucket : Block := BucketTable.fold 0 1 17 10 20 8 emitSource

theorem EdgeRow.emit (h : EdgeRow U a q v s) (hv : v ∈ U)
    (stored : Incidences.Stored G order a s)
    (head : s.regs 10 = .inl (BucketTable.addressOf (Incidences.slot order a N)
      (Incidences.lists G order v).head?)) (ptr : s.regs 4 = .inl p)
    (wide : 2 < 2^w) (space : pool ≤ q) (low : q+N ≤ p)
    (room : p+(rowRecords G order U v).length < 2^w) :
    let xs := rowRecords G order U v
    ∃ t, ExecWithin w emitBucket s t ((Incidences.lists G order v).length*22+2) ∧
      t.regs 4 = .inl (p+xs.length) ∧ OutputsSlice t.mem p xs ∧ Outside s t p xs.length := by
  have sp := Incidences.space enumV order (a := a) (by omega : pool < 2^w)
  unfold Incidences.Stored at stored
  unfold rowRecords at room
  obtain ⟨t,go,_,_,last,out,fr⟩ := stored.transform (b := 14) sp v 0 1 17 10 20 8 4 emitSource
    (by decide) (by decide) (fun i => by omega) (edgeRecord G U) (EdgeRow U a q v)
    (fun d hd => ⟨hd.nil,hd.one⟩) (by
      intro d u hd fr
      refine ⟨hd.toMapping.keep ?_ (fun _ _ _ => congrFun fr.mem_eq _),
        (fr.reg _ (by decide)).trans hd.nil,(fr.reg _ (by decide)).trans hd.two,
        (fr.reg _ (by decide)).trans hd.nodes,(fr.reg _ (by decide)).trans hd.row⟩
      intro j hj
      exact fr.reg j (by simp at hj; rcases hj with rfl|rfl|rfl|rfl <;> decide)) (by
      intro i hi j d hd addr tag cost ptr' lo bound
      have eq := (((Incidences.adjacency order G).mem v i).mp hi).2
      obtain ⟨u,go,last,out,fr⟩ := hd.toMapping.source (G := G) (order := order) i
        (by rw [eq]; exact hd.row) (eq.symm ▸ hv) hd.nodes hd.two addr tag cost ptr' wide space
        (by omega) (bound.trans_lt room)
      have reg := Frame.saved go
      exact ⟨u,go,⟨hd.toMapping.keep (Frame.savedList go _ (by decide))
        (fun k _ hk => fr k (by omega)),(reg 0 rfl).trans hd.nil,(reg 6 rfl).trans hd.two,
        (reg 16 rfl).trans hd.nodes,(reg 2 rfl).trans hd.row⟩,reg 10 rfl,last,out,fr⟩)
    (.inl (by omega)) h (stored.linked v) head ptr
  exact ⟨t,go,last,out,fr⟩

end GraphAlgorithms.Congestion.Network.Regional
