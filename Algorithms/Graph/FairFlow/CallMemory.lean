import Algorithms.Graph.FairFlow.LocateDraw

/-! Local routines may overwrite the stack and scratch area without
losing the graph, the partition rows, or the random table. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
variable [DecidableEq V] [Fintype E] [DecidableEq E] {order : Fin m ≃ E}
    {tape : Tape V b (confidence b b)} {game : Block}
local notation "top" => Incidences.limit a N m
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}

theorem Call.limit_le (h : Call G order q a w endAt ps l x s) :
    l.limit ≤ bound (top+N+N) N b := by
  rw [h.layoutEq]
  exact fits_level _ h.level

theorem Call.bounds (h : Call G order q a w endAt ps l x s) :
    a ≤ top ∧ top+N+N ≤ l.base ∧ l.limit ≤ endAt ∧ l.Fits w := by
  have hi := h.limit_le.trans h.limit
  exact ⟨h.weights.addr,by rw [h.layoutEq]; simp only [layout]; omega,hi,hi.trans_lt h.room⟩

theorem Call.row_end (h : Call G order q a w endAt ps l x s) (r : Fin (gameRounds b K)) :
    drawBase q b N ps.length (depth b-x.remaining)+r.val*N+N ≤ a-3 := by
  have low := h.remaining
  have dep := h.depthBound
  have le := drawBase_le q N ⟨ps.length,h.level⟩ ⟨depth b-x.remaining,by omega⟩
  have row := Nat.mul_le_mul_right N r.isLt
  rw [Nat.succ_mul] at row
  have sz := h.space
  dsimp only at le
  omega

theorem Call.keepBelow (h : Call G order q a w endAt ps l x s)
    (mem : ∀ i, i < l.base → t.mem i = s.mem i) :
    Call G order q a w endAt ps l x t := by
  obtain ⟨dir,lo,_,_⟩ := h.bounds
  have sz := h.space
  refine ⟨h.ok,h.positive,h.remaining,h.depthBound,h.level,h.layoutEq,h.space,h.limit,h.room,
    h.weights.keep (fun i hi => mem i (by omega)),Algebraic.Record.keepSlice h.rows ?_,
    Algebraic.Record.keepSlice h.info ?_,?_⟩
  · intro j _ hj
    rw [Algebraic.Record.cells_length _ (Refinement.row_length _),List.length_cons,Nat.succ_mul] at hj
    apply mem
    rw [h.layoutEq]
    simp only [layout]
    omega
  · intro j _ hj
    simp only [metadata,List.length_cons,List.length_nil] at hj
    exact mem j (by omega)
  intro hr r v
  have row := h.row_end r
  exact (mem _ (by omega)).trans (h.signs hr r v)

end GraphAlgorithms.Congestion.Network.Traversal
