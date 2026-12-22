import Algorithms.Graph.FairFlow.ReadRound

/-! Advance one row in the sign table while counting down the game
rounds. The last iteration leaves the pointer just beyond the draw. -/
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

structure RoundFrame (G : Network V E) (order : Fin m ≃ E) (q a w endAt : ℕ)
    (ps : List (V → V)) (l : Layout (Fintype.card V)) (x : Region V b (confidence b b))
    (xs : List (Region V b (confidence b b))) (ys : List (V × List V)) (i : ℕ) (s : D) :
    Prop extends Call G order q a w endAt ps l x s,
      Positioned (Fintype.card V) (Incidences.limit a (Fintype.card V) m) a b ps.length
        (depth b-x.remaining) q s i where
  active : Active l (Fintype.equivFin V) x xs ys s
  weighed : Weighed G ps x s

theorem Call.countFit (h : Call G order q a w endAt ps l x s) : T < 2^w := by
  have le := drawBase_le q N ⟨ps.length,h.level⟩ ⟨depth b-x.remaining,by
    have := h.remaining
    have := h.depthBound
    omega⟩
  have size := h.space
  have mul := Nat.le_mul_of_pos_right T h.vertices.2
  obtain ⟨lo,hi,_,room⟩ := h.bounds
  have := room.bounds
  unfold Layout.Fits at room
  omega

theorem RoundFrame.guard (h : RoundFrame G order q a w endAt ps l x xs ys i s) :
    (belowLength 0 21).eval w s = some (decide (i < T)) := by
  have fit := h.toCall.countFit
  rw [wordLt_eval (Nat.two_pow_pos w) (by omega : T-i < 2^w) h.active.data.zero h.rounds]
  simp

def advanceDraw : Block :=
  .seq (.op (.alu .wordAdd 20 ![20,3])) (.op (.alu .wordSub 21 ![21,1]))

theorem RoundFrame.advance (h : RoundFrame G order q a w endAt ps l x xs ys i s) (lt : i < T) :
    ∃ t, Exec w advanceDraw s t 2 ∧ RoundFrame G order q a w endAt ps l x xs ys (i+1) t ∧
      t.mem = s.mem := by
  let addr := drawBase q b N ps.length (depth b-x.remaining)+i*N
  have row : addr+N ≤ a-3 := h.toCall.row_end ⟨i,lt⟩
  obtain ⟨lo,hi,_,room⟩ := h.toCall.bounds
  have := room.bounds
  unfold Layout.Fits at room
  have fit := h.toCall.countFit
  have add := exec_wordAdd (dst := 20) h.draw h.size (by omega : addr+N < 2^w)
  let u := s.set 20 (.inl (addr+N))
  have sub := exec_wordSub (s := u) (w := w) (a := 21) (b := 1) (dst := 21) (i := T-i) (j := 1)
    h.rounds h.active.data.one (by omega) (by omega)
  have go : Exec w advanceDraw s (u.set 21 (.inl (T-i-1))) 2 := add.seq sub
  refine ⟨_,go,⟨h.toCall.keep rfl,⟨h.size,h.table,h.levels,h.dir,?_,?_⟩,
    h.active.retain (Frame.savedList go.within _ (by decide)) (fun _ _ _ => rfl),
    ⟨h.weighed.depth,h.weighed.zero,h.weighed.parent⟩⟩,rfl⟩
  · rw [Nat.succ_mul,← Nat.add_assoc]
    rfl
  rw [← Nat.sub_sub]
  rfl

theorem RoundFrame.read (r : Fin T) (h : RoundFrame G order q a w endAt ps l x xs ys r.val s) :
    ∃ t, ExecWithin w roundSigns s t (11*G.regionCharge b K x) ∧
      OutputsSlice t.mem l.tmp (column x.vertices (projection initial (x.draws ⟨0,h.remaining⟩ r))) ∧
      RoundFrame G order q a w endAt ps l x xs ys r.val t ∧
      Kernel.Outside s t l.tmp x.vertices.card ∧ Preserved l endAt s t := by
  obtain ⟨t,go,out,call,active,wt,fr,rest⟩ := h.toCall.gather h.active h.weighed r h.draw
  exact ⟨t,go,out,⟨call,h.toPositioned.afterSigns go,active,wt⟩,fr,rest⟩

end GraphAlgorithms.Congestion.Network.Traversal
