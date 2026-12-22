import Algorithms.Graph.Congestion.BuildAdjacency
import Algorithms.Graph.Congestion.WeightInput

/-! Write the three words used by the recursive weight routine and
initialize the reusable label table with the sentinel vertex count. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] {G : Network V E}
    {a m w p b r : ℕ} {order : Fin m ≃ E} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "top" => Incidences.limit a N m

/-- The physical positions distinguish the two incidences of every edge,
including loops. Weight-only clients can forget these positions. -/
structure IndexedWeights (G : Network V E) (order : Fin m ≃ E) (a w : ℕ) (s : D) : Prop
    extends WeightInput G enumV (Incidences.lists G order) a (Incidences.limit a N m) w s where
  stored : Incidences.Stored G order a s
  fit : Incidences.limit a N m < 2^w

theorem IndexedWeights.keep (h : IndexedWeights G order a w s)
    (fr : ∀ i, i < top+N → t.mem i = s.mem i) : IndexedWeights G order a w t :=
  ⟨h.toWeightInput.keep fr,BucketTable.Holds.keep h.stored (Incidences.space enumV order h.fit)
    (fun i _ hi => fr i (by omega)),h.fit⟩

def resetBounds : Block :=
  .seq (.op (.const 0 (.word 0))) (.seq (.op (.copy 2 16)) (.op (.copy 4 13)))

def initWeight : Block :=
  .seq (Algebraic.Record.emit 0 1 [16,12,13]) (.seq resetBounds (Kernel.fillWord 2))

theorem initWeight_spec (ready : Incidences.Done s N a m) (edges : Incidences.Stored G order a s)
    (low : 3 ≤ a) (room : top+N < 2^w) :
    ∃ t, Exec w initWeight s t (N*6+12) ∧
      IndexedWeights G order a w t ∧
      t.regs 0 = .inl 0 ∧ Kernel.Bounds t N ∧ t.regs 4 = .inl top ∧ t.regs 15 = s.regs 15 ∧
      ∀ j, 3 ≤ j → j < top ∨ top+N ≤ j → t.mem j = s.mem j := by
  have le : a ≤ top := by unfold Incidences.limit; omega
  obtain ⟨u,go,_,data,reg,fr⟩ := Algebraic.Record.emit_spec (w := w) [16,12,13] ready.zero ready.one
    (by decide) (by decide) (by simp; omega)
    (show [16,12,13].map s.regs = [.inl N,.inl a,.inl top] by
      simp [ready.size,ready.dir,ready.next]) (by simp [Algebraic.Record.Valid,admissible]; omega)
  let v := ((u.set 0 (.inl 0)).set 2 (.inl N)).set 4 (.inl top)
  have start : Exec w resetBounds u v 3 := by
    unfold resetBounds
    exact thenDo 2 (exec_word (by omega)) <| thenDo 1
      (exec_copy (n := N) (by exact (reg 16 (by decide)).trans ready.size) (by omega))
      (exec_copy (n := top) (by exact (reg 13 (by decide)).trans ready.next) (by omega))
  have head : Kernel.Bounds v N := ⟨(reg 1 (by decide)).trans ready.one,rfl⟩
  obtain ⟨t,fill,_,out,k,rest⟩ := Kernel.fillWord_spec head (p := top) rfl head.len
    (by decide) (by omega) room.le (by omega)
  have keep (j : ℕ) (lo : 3 ≤ j) (hj : j < top ∨ top+N ≤ j) : t.mem j = s.mem j :=
    (rest j hj).trans (fr j (.inr lo))
  have sp := Incidences.space enumV order (a := a) (by omega : top < 2^w)
  have stored : Incidences.Stored G order a t :=
    BucketTable.Holds.keep edges sp (fun j lo hi => keep j (by omega) (.inl hi))
  refine ⟨t,?_,⟨⟨(rest 0 (.inl (by omega))).trans data.1,(rest 1 (.inl (by omega))).trans data.2.1,
    (rest 2 (.inl (by omega))).trans data.2.2.1,by omega,le,fun i => out (enumV i),
    a,top,_,_,le_rfl,sp,stored⟩,stored,by omega⟩,k 0 (by decide),
    ⟨(k _ (by decide)).trans head.one,k _ (by decide)⟩,k _ (by decide),
    (k 15 (by decide)).trans (reg 15 (by decide)),keep⟩
  rw [show N*6+12 = 6+(3+(N*6+3)) by omega]
  exact go.seq (start.seq fill)

end GraphAlgorithms.Congestion.Network.Traversal
