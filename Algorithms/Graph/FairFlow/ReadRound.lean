import Algorithms.Graph.FairFlow.PrepareMask
import Algorithms.Graph.FairFlow.RoundSigns
import Algorithms.Graph.Congestion.Theory.Implicit

/-! Start a projection directly in the traversal's scratch column.
For later rounds this is the input to the earlier sparse updates. -/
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
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)}

theorem Call.gather (h : Call G order q a w endAt ps l x s)
    (act : Active l enumV x xs ys s) (wt : Weighed G ps x s) (r : Fin (gameRounds b K))
    (ptr : s.regs 20 = .inl (drawBase q b N ps.length (depth b-x.remaining)+r.val*N)) :
    ∃ t, ExecWithin w roundSigns s t (11*G.regionCharge b K x) ∧
      OutputsSlice t.mem l.tmp (column x.vertices (projection initial (x.draws ⟨0,h.remaining⟩ r))) ∧
      Call G order q a w endAt ps l x t ∧ Active l enumV x xs ys t ∧ Weighed G ps x t ∧
      Kernel.Outside s t l.tmp x.vertices.card ∧ Preserved l endAt s t := by
  obtain ⟨dir,lo,hi,room⟩ := h.bounds
  have le := room.bounds
  have small := card_le_univ x.vertices
  have low := h.weights.lower
  have row := h.row_end r
  have live := act.data.active
  have space : l.tmp+N < 2^w := room
  obtain ⟨t,go,out,fr⟩ := roundSigns_spec (w := w) (x.draws ⟨0,h.remaining⟩ r) act.data.zero
    act.data.one ptr act.data.src act.len act.data.tmp (by omega) (by omega) (by omega)
    (by omega) act.data.head.1 (fun v _ => h.signs h.remaining r v)
  have size := G.induced_size x.vertices
  rw [projection_initial]
  refine ⟨t,go.mono (by unfold regionCharge; omega : _ ≤ 11*G.regionCharge b K x),out,h.keepBelow (fun i g => fr i (.inl (by omega))),
    act.retain (Frame.savedList go _ (by decide)) (fun j _ g => fr j (.inl (by omega))),
    ⟨(Frame.saved go 15 (by decide)).trans wt.depth,(Frame.saved go 11 (by decide)).trans wt.zero,
      (Frame.saved go 8 (by decide)).trans wt.parent⟩,fr,?_⟩
  intro i g
  change l.tmp+N ≤ endAt at hi
  exact fr i (by omega)

def firstRound (b : ℕ) (pos : 0 < b) : Fin (gameRounds b (confidence b b)) :=
  ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (gameRounds_ge pos _)⟩

structure Projected (G : Network V E) (order : Fin m ≃ E) (q a w endAt : ℕ)
    (ps : List (V → V)) (l : Layout (Fintype.card V)) (x : Region V b (confidence b b))
    (s : D) : Prop extends Located G order q a w endAt ps l x s where
  values : OutputsSlice s.mem l.tmp (column x.vertices
    (projection (Position.start x.vertices).rows
      (x.draws ⟨0,remaining⟩ (firstRound b (Nat.zero_lt_of_lt level)))))

theorem Positioned.afterSigns {i j r : ℕ} (h : Positioned n p a b i j q s r)
    (go : ExecWithin w roundSigns s t H) : Positioned n p a b i j q t r := by
  exact ⟨(Frame.saved go 3 (by decide)).trans h.size,(Frame.saved go 4 (by decide)).trans h.table,
    (Frame.saved go 5 (by decide)).trans h.levels,(Frame.saved go 7 (by decide)).trans h.dir,
    (Frame.saved go 20 (by decide)).trans h.draw,(Frame.saved go 21 (by decide)).trans h.rounds⟩
theorem LocalMask.of_projected
    (body : MaskFor G b w H endAt game (Projected G order q a w endAt)) :
    LocalMask G order b q a w (20+(11+H)) endAt (.seq locateDraw (.seq roundSigns game)) := by
  apply LocalMask.of_located
  apply body.prepend
  intro ps l x xs ys s h act wt
  let r := firstRound b (Nat.zero_lt_of_lt h.level)
  obtain ⟨t,go,out,call,active,price,_,keep⟩ :=
    h.toCall.gather act wt r (by simpa [r,firstRound] using h.draw)
  refine ⟨t,go,⟨⟨call,h.toPositioned.afterSigns go⟩,out⟩,active,price,keep⟩

end GraphAlgorithms.Congestion.Network.Traversal
