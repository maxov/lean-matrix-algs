import Algorithms.Graph.FairFlow.RoundFrame

/-! Save the live game registers used by a sparse matrix product.
The save area begins at the traversal's first free address. -/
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

def savedRound : List Reg := [2,3,4,5,7,8,11,14,15,16]

theorem RoundFrame.valid (h : live i s) :
    Algebraic.Record.Valid w (savedRound.map s.regs) := by
  have le := h.toCall.bounds
  have size := le.2.2.2.bounds
  have fit : l.limit < 2^w := le.2.2.2
  have low := h.active.data.active
  have dep := h.depthBound
  have nl := h.level
  have total := h.limit.trans_lt h.room
  unfold bound depth at total
  unfold depth at dep
  have card := card_le_univ x.vertices
  simp only [savedRound,List.map_cons,List.map_nil,h.active.len,h.size,h.table,h.levels,h.dir,
    h.weighed.parent,h.weighed.zero,h.active.data.src,h.weighed.depth,h.active.data.base]
  simp [Algebraic.Record.Valid,admissible]
  omega

theorem RoundFrame.retain (h : live i s)
    (k : ∀ j ∈ savedRound, t.regs j = s.regs j)
    (fr : ∀ j ∈ ([0,1,17,18,19,20,21] : List Reg), t.regs j = s.regs j)
    (mem : ∀ j, j < l.mask → t.mem j = s.mem j) :
    live i t := by
  have le := h.toCall.bounds.2.2.2.bounds
  refine ⟨h.toCall.keepBelow (fun j hj => mem j (by omega)),⟨(k 3 (by decide)).trans h.size,
    (k 4 (by decide)).trans h.table,(k 5 (by decide)).trans h.levels,(k 7 (by decide)).trans h.dir,
    (fr 20 (by decide)).trans h.draw,(fr 21 (by decide)).trans h.rounds⟩,
    h.active.retain ?_ (fun j _ hj => mem j (by omega)),
    ⟨(k 15 (by decide)).trans h.weighed.depth,(k 11 (by decide)).trans h.weighed.zero,
      (k 8 (by decide)).trans h.weighed.parent⟩⟩
  intro j hj
  simp at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact k _ (by decide) | exact fr _ (by decide)

theorem RoundFrame.recover {prog : Block} (h : live i s) (go : ExecWithin w prog s t H)
    (saved : savedRound.map t.regs = savedRound.map s.regs)
    (untouched : ([0,1,17,18,19,20,21] : List Reg).all fun j =>
      prog.ops.all fun o => decide (Frame.destination o ≠ some j))
    (mem : ∀ j, j < l.mask → t.mem j = s.mem j) :
    live i t := by
  have k := List.map_eq_map_iff.mp saved
  have fr := Frame.savedList go _ untouched
  exact h.retain k fr mem

end GraphAlgorithms.Congestion.Network.Traversal
