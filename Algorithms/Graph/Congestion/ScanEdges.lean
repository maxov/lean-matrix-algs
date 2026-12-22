import Algorithms.Machine.Record.Fold
import Algorithms.Graph.Congestion.AddIncidence

/-! Convert a length-prefixed graph to adjacency lists in one scan,
touching only the directory and its node pool. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Incidences
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence MatrixAlgorithms
variable {V E : Type} [DecidableEq V] [Fintype V] {G : Network V E}
    {a m w p : ℕ} {order : Fin m ≃ E} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open scoped Classical

def scanEdges : Block := .loop (belowLength 3 2) addEdge

def lists (G : Network V E) (order : Fin m ≃ E) :=
  Buckets.group G.endpoint (history order m)

def Stored (G : Network V E) (order : Fin m ≃ E) (a : ℕ) (s : D) :=
  BucketTable.Holds s (row enumV a) (slot order a N) (fun i => (enumV (G.neighbor i)).val)
    G.capacityAt (lists G order) (Buckets.pointers G.endpoint (history order m))

theorem scanEdges_spec (fit : limit a N m < 2^w) (sep : p+3*m+3 ≤ a)
    (head : Header s m a p) (data : OutputsSlice s.mem p (G.indexedBy order).cells)
    (idx : s.regs 3 = .inl 0) (ptr : s.regs 13 = .inl (a+N))
    (empty : ∀ v, s.mem (row enumV a v) = .inl 0) :
    ∃ t, Exec w scanEdges s t (m*27+2) ∧ t.regs 13 = .inl (limit a N m) ∧
      Stored G order a t ∧ Frame (M := real) scratch (Set.Ico a (limit a N m)) s t := by
  let I (j : ℕ) (u : D) := u.regs 3 = .inl j ∧ u.regs 13 = .inl (a+N+6*j) ∧
    Partial G order a (history order j) u ∧ Frame (M := real) scratch (Set.Ico a (limit a N m)) s u
  have start : I 0 s := ⟨idx,by simpa using ptr,by rw [history]; exact .empty empty,.refl _⟩
  have preserve (i : ℕ) (u : D) (ok : I i u) : Header u m a p := by
    obtain ⟨_,_,_,fr⟩ := ok
    exact ⟨(fr.reg _ (by unfold scratch; decide)).trans head.one,(fr.reg _ (by unfold scratch; decide)).trans head.len,
      (fr.reg _ (by unfold scratch; decide)).trans head.rows,(fr.reg _ (by unfold scratch; decide)).trans head.cols,
      (fr.reg _ (by unfold scratch; decide)).trans head.weights,(fr.reg _ (by unfold scratch; decide)).trans head.dir⟩
  have small : m < 2^w := by unfold limit at fit; omega
  obtain ⟨t,run,_,endAt,all,out⟩ := scanExact (body := addEdge) (b := 25) 3 2 small I
    (fun i u ok => ⟨ok.1,(preserve i u ok).len⟩) start (by
      intro i u ok hi
      have edges : OutputsSlice u.mem p (G.indexedBy order).cells := by
        apply Algebraic.Record.keepSlice data
        intro j _ upper
        rw [Graph.cells_length] at upper
        exact ok.2.2.2.mem j (by simp [Set.mem_Ico]; omega)
      obtain ⟨v,run,inc,next,h,fr⟩ := addEdge_spec ⟨i,hi⟩ ok.2.2.1 fit sep
        (preserve i u ok) edges ok.1 ok.2.1
      exact ⟨v,run,inc,next,h,ok.2.2.2.trans fr⟩)
  exact ⟨t,run,endAt,all.finish (unique order m) (complete order),out⟩

end GraphAlgorithms.Congestion.Network.Incidences
