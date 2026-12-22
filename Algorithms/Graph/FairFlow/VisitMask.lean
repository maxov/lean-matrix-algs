import Algorithms.Graph.FairFlow.MaskCall

/-! Supply every active game directly from the global tape and the
certified sequence of visits. The program for a local mask does not
have to reconstruct the traversal history. -/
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
variable {u z : Data real 25}

theorem LocalMask.during (run : LocalMask G order b q a w H endAt game)
    (measured : G.measuredCalls b tape) (data : Draws q a tape (view (localReg 1) z))
    (start : Ready G order a b w z u)
    (limit : bound (top+N+N) N b ≤ endAt) (room : endAt < 2^w) :
    letI : FairRoutine V E := computedRoutine b
    SC.During (G.advance b K) (Masks G b K w (top+N+N) H endAt u game) b ([],[]) tape := by
  let _ : FairRoutine V E := computedRoutine b
  dsimp only [measuredCalls] at measured
  apply measured.indexed (I := fun i state => state.1.length = i) rfl
  intro i state len visit
  refine ⟨?_,by simp [advance,len]⟩
  intro short d rows h A localTape xs ys v x reach _ pos act wt _ safe
  let l := layout N b (top+N+N) state.1.length
  have before : top+N+N ≤ l.base := by simp only [l,layout]; omega
  have small : a ≤ top := by unfold Incidences.limit; omega
  have keep (j : ℕ) (lo : 3 ≤ j) (hi : j < a) : v.mem j = z.mem j :=
    (safe j (.inl (by change j < l.base; omega))).trans
      ((rows.keep j (.inl (by omega))).trans (start.keep j lo (.inl hi)))
  have first : OutputsSlice d.mem (top+N) (Refinement.row enumV id) := by
    apply Algebraic.Record.keepSlice start.first
    intro j _ hj
    rw [Refinement.row_length] at hj
    exact rows.keep _ (.inl hj)
  have all : OutputsSlice v.mem (top+N) ((id::state.1).flatMap (Refinement.row enumV)) := by
    apply Algebraic.Record.keepSlice (mem := d.mem)
    · rw [List.flatMap_cons]
      apply joinSlices first
      rw [Refinement.row_length]
      exact rows.rows
    intro j _ hj
    rw [Algebraic.Record.cells_length _ (Refinement.row_length _),List.length_cons,Nat.succ_mul] at hj
    exact safe j (.inl (by simp only [layout]; omega))
  have sz := data.space
  have low := data.start
  have info : OutputsSlice v.mem (a-3) (metadata q b N) := by
    apply Algebraic.Record.keepSlice data.info
    intro j lo hi
    simp only [metadata,List.length_cons,List.length_nil] at hi
    exact keep j (by omega) (by omega)
  obtain ⟨j,loc,draw⟩ := reach.draw
  have sign := data.words.row (t := v) i j (fun x lo hi => keep x (by omega) (by omega))
  rw [← draw,loc,← len] at sign
  obtain ⟨t,go,active,price,marked,rest⟩ := run state.1 l h A localTape xs ys v
    ⟨visit A (reach.visit pos),pos,by simp,reach.suffix.le,short,rfl,sz,limit,room,
      start.weights.keep (fun x hx => (safe x (.inl (by change x < l.base; omega))).trans
        (rows.keep x (.inl (by omega)))),all,info,fun _ => sign⟩ act wt
  exact ⟨t,go,active,price,marked,fun x hx => (rest x hx).trans (safe x hx)⟩

theorem LocalMask.fromTable (run : LocalMask G order b q a w H endAt game)
    (measured : G.measuredCalls b tape) (data : Draws q a tape (view (localReg 1) z))
    (input : Incidences.Input (view (localReg 1) z) N a p)
    (edges : OutputsSlice z.mem p (G.indexedBy order).cells)
    (count : z.regs 24 = .inl b) (sep : p+3*m+3 ≤ q) (wide : 72 < 2^w)
    (limit : bound (top+N+N) N b ≤ endAt) (room : endAt < 2^w) :
    letI : FairRoutine V E := computedRoutine b
    ∃ t, ExecWithin w (fromGraph game) z t (graphCost N m b H) ∧
      OutputsSlice t.mem (top+N) ((id::(G.generate b K tape).1).flatMap (Refinement.row enumV)) ∧
      t.regs 24 = .inl 0 ∧ Locations N a top t ∧
      ∀ j, 3 ≤ j → j < a ∨ endAt ≤ j → t.mem j = z.mem j := by
  let _ : FairRoutine V E := computedRoutine b
  exact fromGraph_spec input edges count (by have := data.space; omega) wide
    (fun _ ready => run.during measured data ready limit room) limit room

end GraphAlgorithms.Congestion.Network.Traversal
