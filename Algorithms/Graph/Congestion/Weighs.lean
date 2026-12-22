import Algorithms.Graph.Congestion.Weigh
import Algorithms.Graph.Congestion.RunHierarchy

/-! The traversal's weight pass requires no per-region oracle.
The stable input consists of an adjacency directory, a reusable
sentinel table and the identity row before the generated rows. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {n w a p r j b k endAt : ℕ} {s : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {ps : List (V → V)} {l : Layout n} {x : Region V b k}

theorem WeightInput.weighs (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (room : l.Fits w) (base : l.base = r+n+n) (sep : p+n ≤ r)
    (prev : OutputsSlice s.mem r (Refinement.row e (last id ps))) :
    Weighs G ps l e x w 29 endAt s (fun _ _ => True) Traversal.weigh := by
  intro z xs ys d _ _ _ active dep safe
  have input : WeightInput G e q a p w d := h.keep (fun i hi => safe i (.inl (by omega)))
  have row : OutputsSlice d.mem r (Refinement.row e (last id ps)) := by
    apply Algebraic.Record.keepSlice prev
    intro i _ hi
    rw [Refinement.row_length] at hi
    exact safe i (.inl (by omega))
  have le := room.bounds
  have live := active.data.active
  have fit : l.pending+Indexed.GroupStream.size ys+z.vertices.card < 2^w :=
    (live.trans (le.2.2.2.1.trans le.2.2.2.2.1)).trans_lt room
  obtain ⟨t,go,mem,total,zero⟩ := input.weigh adj active.data.zero active.data.one
    (active.data.base.trans (by rw [base])) active.data.src active.len sep
    (by omega) fit row active.data.head.1
  refine ⟨t,go.mono (by unfold regionCharge; omega),
    ⟨active.data.keep ?_ (fun i _ _ => congrFun mem i),Stack.Records.keep active.tail
      (Frame.saved go 17 (by decide)) (fun i _ _ => congrFun mem i),
      (Frame.saved go 2 (by decide)).trans active.len⟩,
    ⟨(Frame.saved go 15 (by decide)).trans dep,zero,total⟩,trivial,
    fun i hi => (congrFun mem i).trans (safe i hi)⟩
  intro i hi
  apply Frame.saved go
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

omit [DecidableEq V] [Fintype V] in
theorem previous_row (first : OutputsSlice s.mem r (Refinement.row e id))
    (rows : OutputsSlice s.mem (r+n) (ps.flatMap (Refinement.row e))) :
    OutputsSlice s.mem (r+ps.length*n) (Refinement.row e (last id ps)) := by
  have all : OutputsSlice s.mem r ((id::ps).flatMap (Refinement.row e)) :=
    joinSlices first (by rw [Refinement.row_length]; exact rows)
  have eq : id::ps = (id::ps).dropLast ++ [last id ps] :=
    (List.dropLast_append_getLast (show id::ps ≠ [] by simp)).symm
  rw [eq,List.flatMap_append] at all
  have right := (splitCells all).2
  simpa [Algebraic.Record.cells_length _ (Refinement.row_length e)] using right

end GraphAlgorithms.Congestion.Network.Traversal
