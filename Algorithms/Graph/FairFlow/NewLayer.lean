import Algorithms.Graph.FairFlow.LayerWriter
import Algorithms.Graph.FairFlow.WeightCursor

/-! Store the updated mask and new projection record together.
The history cursor is returned through register 6. -/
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
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}
variable {us : List (Shipment V)} {j : ℕ} {y' : Position V} {C : Finset V}

def newLayer (r : ℕ) (writer : Block) : Block :=
  .seq weightCursor <| .seq (.op (.const 22 (.word r))) (useWorkspace (.seq updateWeights writer))

theorem RoundFrame.newLayer (h : live i s) (lt : i < T)
    (writer : LayerWriter V w H r endAt game)
    (step : UpdateStream G (last id ps) x.vertices y y' us)
    (eq : y'.active = y.active \ C)
    (ptr : s.mem l.header = .inl j) (lo : l.layers ≤ j)
    (space : j+3*(2*us.length+x.vertices.card)+3+x.vertices.card ≤ r)
    (room : r+roundRegs.length+(localCells x.vertices us).length ≤ endAt)
    (active : OutputsSlice s.mem l.mask (flags x.vertices y.active))
    (cut : OutputsSlice s.mem l.tmp (flags x.vertices C))
    (weights : OutputsSlice s.mem j (charges G (last id ps) x.vertices))
    (transfers : OutputsSlice s.mem (r+roundRegs.length) (localCells x.vertices us)) :
    ∃ t, ExecWithin w (Traversal.newLayer r game) s t ((2*H+76)*G.regionCharge b K x) ∧
      live i t ∧ LayerOutput G l x.vertices y y' j endAt t ∧
      (∀ k, l.layers ≤ k → k < j → t.mem k = s.mem k) ∧ Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  let d := masked y'.active (G.rootWeight (last id ps) x.vertices)
  let cells := layerCells x.vertices d us
  have low : l.tmp+x.vertices.card ≤ l.limit := Nat.add_le_add_left (card_le_univ _) _
  have tmp : l.tmp = l.mask+N := rfl
  have layer : l.layers = l.limit+savedRound.length+1 := rfl
  have fit : j+cells.length+x.vertices.card ≤ r := by
    unfold cells
    rw [layerCells_length]
    omega
  have width := h.room
  obtain ⟨v,setup,ready,src,_,_,mem⟩ := h.cursor ptr lo (by omega)
  have set := exec_word (s := v) (dst := 22) (by omega : r < 2^w)
  let z := v.set 22 (.inl r)
  have start : live i z := ready.recover set.within rfl rfl (fun _ _ => rfl)
  let Q (u : D) := OutputsSlice u.mem l.mask (flags x.vertices y'.active) ∧
    OutputsSlice u.mem j cells ∧ u.regs 6 = .inl (j+cells.length) ∧
    ∀ k, l.layers ≤ k → k < j → u.mem k = s.mem k
  obtain ⟨t,go,fr,_,⟨u,⟨act,data,addr,old⟩,back⟩,keep⟩ := start.protectState
    (game := .seq updateWeights game) (H := x.vertices.card*23+9+H*(x.vertices.card+us.length+1))
    lt.le (r := r) rfl le_rfl (by omega) (by omega) Q (by
      intro e f topPtr push
      have same (k) (hk : k < r ∨ r+roundRegs.length ≤ k) : e.mem k = s.mem k :=
        (push.mem k (by simp; omega)).trans (congrFun mem k)
      have col : OutputsSlice e.mem j (column x.vertices (G.rootWeight (last id ps) x.vertices)) := by
        rw [column_eq]
        apply Algebraic.Record.keepSlice weights
        intro k _ hk
        rw [charges,← column_eq,column_length] at hk
        exact same k (by omega)
      have base : e.regs 6 = .inl j := (push.reg 6 (by decide)).trans src
      obtain ⟨v,update,act,mass,k,rest⟩ := updateWeights_spec (w := w)
        (z := l.mask) ⟨f.active.data.one,f.active.len⟩ f.size f.active.data.tmp base (by omega)
        (by omega) (flags_keep active fun k hk => same k (by omega))
        (Algebraic.Record.keepSlice cut fun k _ hk => same k (by rw [flags,column_length] at hk; omega)) col
      rw [← eq] at act mass
      have rows : OutputsSlice v.mem (r+roundRegs.length) (localCells x.vertices us) :=
        Algebraic.Record.keepSlice transfers (fun j hj _ =>
          (rest j (by omega)).trans (same j (.inr hj)))
      obtain ⟨u,run,out,next,saved,safe⟩ := writer x.vertices d us l.tmp j v step.localKeys
        ⟨(k 1 (by decide)).trans f.active.data.one,(k 2 (by decide)).trans f.active.len⟩
        ((k 0 (by decide)).trans f.active.data.zero) ((k 18 (by decide)).trans f.active.data.tmp)
        ((k 6 (by decide)).trans base) ((k 22 (by decide)).trans topPtr) (by omega) fit room width mass rows

      refine ⟨u,update.seq run,?_,fun j hj => (safe j (by omega)).trans (rest j (by omega)),
        flags_keep act (fun j hj => safe j (by omega)),out,next,fun j hj gj =>
          (safe j (by omega)).trans ((rest j (by omega)).trans (same j (by omega)))⟩
      intro j hj
      apply (saved j hj).trans
      simp at hj
      rcases hj with rfl|rfl|rfl <;> exact k _ (by decide))
  refine ⟨t,(setup.within.seq (set.within.seq go)).mono ?_,fr,
    step.output ?_ ?_ ((back.reg 6 (by decide)).trans addr) (by exact fit.trans (by omega)),
    fun k hk gk => (congrFun back.mem_eq k).trans (old k hk gk),
    fun k hk => (keep k (by omega)).trans (congrFun mem k)⟩
  · have := G.induced_size x.vertices
    have := step.size
    have price := Nat.mul_le_mul_left H
      (show x.vertices.card+us.length+1 ≤ 2*G.regionCharge b K x by unfold regionCharge; omega)
    rw [show roundRegs.length = 15 by rfl,Nat.add_mul,mul_comm 2 H,mul_assoc]
    unfold regionCharge at price ⊢
    omega
  · rwa [back.mem_eq]
  rwa [back.mem_eq]

end GraphAlgorithms.Congestion.Network.Traversal
