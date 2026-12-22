import Algorithms.Graph.FairFlow.SpokeBlock

/-! Pass the source side to the three capacity scans. Reuse the save
area and the workspace after the side, keeping all solver input columns. -/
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

def capStart (r n : ℕ) := sideStart r n+n

def writeCaps (b : ℕ) : Block := .seq weightCursor (useWorkspace (spokeBlock b))

theorem RoundFrame.spokes (h : live i s) (lt : i < T) {W L : Finset V} (sub : L ⊆ W)
    (atPtr : s.mem l.header = .inl r) (lo : l.layers ≤ r)
    (space : r+x.vertices.card+sideSpace x.vertices.card ≤ endAt)
    (act : OutputsSlice s.mem l.mask (flags x.vertices W))
    (weights : OutputsSlice s.mem r (charges G (last id ps) x.vertices))
    (selected : OutputsSlice s.mem (sideStart r x.vertices.card) (flags x.vertices L)) :
    ∃ t, ExecWithin w (writeCaps b) s t (48*x.vertices.card+91) ∧ live i t ∧
      t.regs 22 = .inl (r+x.vertices.card) ∧
      SpokeRows x.vertices (gameCaps G b (last id ps) x.vertices W L)
        (capStart r x.vertices.card) t.mem ∧
      OutputsSlice t.mem (sideStart r x.vertices.card) (flags x.vertices L) ∧
      ∀ j, j < r+x.vertices.card ∨ endAt ≤ j → t.mem j = s.mem j := by
  let n := x.vertices.card
  let z := sideStart r n
  have start : z = r+n+roundRegs.length := rfl
  have low : l.mask+n ≤ r := by
    have tmp : l.mask+N = l.tmp := rfl
    have layer : l.layers = l.tmp+N+savedRound.length+1 := rfl
    have : n ≤ N := card_le_univ _
    omega
  unfold sideSpace at space
  have room := h.room
  obtain ⟨v,setup,ready,src,ptr,mask,mem⟩ := h.cursor atPtr lo (by omega)
  let c := gameCaps G b (last id ps) x.vertices W L
  obtain ⟨t,go,frame,base,⟨caps,side⟩,keep⟩ := ready.protect (H := 48*n+25)
    (game := spokeBlock b) lt.le ptr (by omega) (by omega)
    (fun m => SpokeRows x.vertices c (z+n) m ∧ OutputsSlice m z (flags x.vertices L)) (by
      intro d fr dest push
      have same (j) (hj : j < r+n ∨ z ≤ j) : d.mem j = s.mem j :=
        (push.mem j (by simp; omega)).trans (congrFun mem j)
      have bits : OutputsSlice d.mem l.mask (flags x.vertices W) := by
        apply Algebraic.Record.keepSlice act
        intro j _ hj
        rw [flags,column_length] at hj
        exact same j (by omega)
      have col : OutputsSlice d.mem r (column x.vertices (G.rootWeight (last id ps) x.vertices)) := by
        rw [column_eq]
        apply Algebraic.Record.keepSlice weights
        intro j _ hj
        rw [charges,← column_eq,column_length] at hj
        exact same j (.inl hj)
      have pick : OutputsSlice d.mem z (flags x.vertices L) :=
        Algebraic.Record.keepSlice selected (fun j hj _ => same j (.inr hj))
      obtain ⟨u,run,saved,safe,out⟩ := spokeBlock_spec (w := w) (z := z) b sub
        ⟨fr.active.data.one,fr.active.len⟩ ((push.reg 23 (by decide)).trans mask) dest
        ((push.reg 6 (by decide)).trans src) (by omega) (by omega) (by omega) bits pick col
      refine ⟨u,run,saved,fun j hj => safe j (by omega),out,Algebraic.Record.keepSlice pick ?_⟩
      intro j _ hj
      rw [flags,column_length] at hj
      exact safe j (.inl hj))
  exact ⟨t,(setup.within.seq go).mono (by rw [show roundRegs.length = 15 by rfl]; omega),
    frame,base,caps,side,fun j hj => (keep j hj).trans (congrFun mem j)⟩

end GraphAlgorithms.Congestion.Network.Traversal
