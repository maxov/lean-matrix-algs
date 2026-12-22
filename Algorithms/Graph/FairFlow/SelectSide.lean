import Algorithms.Graph.FairFlow.SplitColumn
import Algorithms.Graph.FairFlow.WeightCursor
import Algorithms.Graph.FairFlow.TestMass

/-! Select the source side after the mass test. Use scratch space after
the weights and restore the game before handing off to the fair cut. -/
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

def sideStart (r n : ℕ) := r+n+roundRegs.length
def sideSpace (n : ℕ) := roundRegs.length+6*n+1
def chooseSide : Block :=
  .seq weightCursor (useWorkspace (.seq (.op (.copy 5 6)) Tournament.maskedSplit))

theorem RoundFrame.split (h : live i s) (lt : i < T) (W : Finset V) (p : V → ℝ)
    (sub : W ⊆ x.vertices) (stop : ¬G.stopped (last id ps) x.vertices W)
    (atPtr : s.mem l.header = .inl r) (lo : l.layers ≤ r)
    (space : r+x.vertices.card+sideSpace x.vertices.card ≤ endAt)
    (act : OutputsSlice s.mem l.mask (flags x.vertices W))
    (weights : OutputsSlice s.mem r (charges G (last id ps) x.vertices))
    (keys : OutputsSlice s.mem l.tmp (column x.vertices p)) :
    ∃ t, ExecWithin w chooseSide s t (Tournament.maskedTime x.vertices.card+67) ∧ live i t ∧
      t.regs 22 = .inl (r+x.vertices.card) ∧
      OutputsSlice t.mem (sideStart r x.vertices.card)
        (flags x.vertices (gameSide W (G.rootWeight (last id ps) x.vertices) p)) ∧
      ∀ j, j < r+x.vertices.card ∨ endAt ≤ j → t.mem j = s.mem j := by
  unfold sideSpace at space
  have low : l.tmp+x.vertices.card ≤ l.limit := Nat.add_le_add_left (card_le_univ _) _
  have tmp : l.tmp = l.mask+N := rfl
  have hd : l.header = l.limit+savedRound.length := rfl
  have layer : l.layers = l.header+1 := rfl
  have room := h.room
  have pos : 0 < ∑ v ∈ W, G.rootWeight (last id ps) x.vertices v := by
    linarith [lt_of_not_ge (mt stopped_iff.mpr stop),h.positive]
  obtain ⟨v,setup,ready,src,ptr,mask,mem⟩ := h.cursor atPtr lo (by omega)
  let result := flags x.vertices (gameSide W (G.rootWeight (last id ps) x.vertices) p)
  obtain ⟨t,go,frame,base,out,keep⟩ := ready.protect (H := 1+Tournament.maskedTime x.vertices.card)
    (game := .seq (.op (.copy 5 6)) Tournament.maskedSplit) lt.le ptr (by omega) (by omega)
    (fun m => OutputsSlice m (sideStart r x.vertices.card) result) (by
      intro d fr dest push
      have read := exec_copy (dst := 5) ((push.reg 6 (by decide)).trans src) (by omega : r < 2^w)
      let u := d.set 5 (.inl r)
      have same (j) (hj : j < r+x.vertices.card) : u.mem j = s.mem j :=
        (push.mem j (by simp; omega)).trans (congrFun mem j)
      have bits : OutputsSlice u.mem l.mask (flags x.vertices W) :=
        flags_keep act fun j hj => same j (by omega)
      have col : OutputsSlice u.mem r (column x.vertices (G.rootWeight (last id ps) x.vertices)) := by
        rw [column_eq]
        apply Algebraic.Record.keepSlice weights
        intro j _ hj
        rw [charges,← column_eq,column_length] at hj
        exact same j hj
      have proj : OutputsSlice u.mem l.tmp (column x.vertices p) := by
        apply Algebraic.Record.keepSlice keys
        intro j _ hj
        rw [column_length] at hj
        exact same j (by omega)
      obtain ⟨z,run,answer,safe⟩ := splitColumn_spec (w := w) (s := u) (q := r) sub
        (fun _ _ => G.degree_nonneg _ _) pos ⟨fr.active.data.one,fr.active.len⟩
        fr.active.data.zero dest ((push.reg 23 (by decide)).trans mask) rfl fr.active.data.tmp
        (by omega) (by omega) (by omega) (by omega) bits col proj
      have all := read.within.seq run
      exact ⟨z,all,Frame.savedList all _ (by rfl),fun j hj => safe j (by omega),answer⟩)
  exact ⟨t,(setup.within.seq go).mono (by rw [show roundRegs.length = 15 by rfl]; omega),
    frame,base,out,fun j hj => (keep j hj).trans (congrFun mem j)⟩

end GraphAlgorithms.Congestion.Network.Traversal
