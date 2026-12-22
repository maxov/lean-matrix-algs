import Algorithms.Graph.FairFlow.LocateDraw

/-! Compose local preparation steps without reopening the hierarchy
proof. The first step supplies a draw pointer from the sampled table. -/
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

theorem MaskFor.prepend {F : ℕ} {prep : Block}
    {P Q : List (V → V) → Layout (Fintype.card V) → Region V b (confidence b b) → D → Prop}
    (body : MaskFor G b w H endAt game Q)
    (run : ∀ ps l x xs ys s, P ps l x s → Active l enumV x xs ys s → Weighed G ps x s →
      ∃ t, ExecWithin w prep s t (F*G.regionCharge b K x) ∧ Q ps l x t ∧
        Active l enumV x xs ys t ∧ Weighed G ps x t ∧ Preserved l endAt s t) :
    MaskFor G b w (F+H) endAt (.seq prep game) P := by
  intro ps l d A u xs ys s x h act wt
  obtain ⟨t,go,h',act',wt',fr⟩ := run ps l x xs ys s h act wt
  obtain ⟨z,rest,out,meas,mark,safe⟩ := body ps l d A u xs ys t h' act' wt'
  exact ⟨z,(go.seq rest).mono (by rw [Nat.add_mul]),out,meas,mark,
    fun i hi => (safe i hi).trans (fr i hi)⟩

theorem Call.keep (h : Call G order q a w endAt ps l x s)
    (mem : t.mem = s.mem) : Call G order q a w endAt ps l x t := by
  exact ⟨h.ok,h.positive,h.remaining,h.depthBound,h.level,h.layoutEq,h.space,h.limit,h.room,
    h.weights.keep (fun i _ => congrFun mem i),by rw [mem]; exact h.rows,
    by rw [mem]; exact h.info,fun r i v => (congrFun mem _).trans (h.signs r i v)⟩

structure Located (G : Network V E) (order : Fin m ≃ E) (q a w endAt : ℕ)
    (ps : List (V → V)) (l : Layout (Fintype.card V)) (x : Region V b (confidence b b))
    (s : D) : Prop extends Call G order q a w endAt ps l x s,
      Positioned (Fintype.card V) (Incidences.limit a (Fintype.card V) m) a b ps.length
        (depth b-x.remaining) q s

theorem LocalMask.of_located
    (body : MaskFor G b w H endAt game (Located G order q a w endAt)) :
    LocalMask G order b q a w (20+H) endAt (.seq locateDraw game) := by
  apply body.prepend
  intro ps l x xs ys s h act wt
  obtain ⟨t,run,pos,mem⟩ := h.locate act.data.toFixed wt
  have go := run.within
  exact ⟨t,go.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),⟨h.keep mem,pos⟩,
    act.retain (Frame.savedList go _ (by decide)) (fun j _ _ => congrFun mem j),
    ⟨(Frame.saved go 15 (by decide)).trans wt.depth,(Frame.saved go 11 (by decide)).trans wt.zero,
      (Frame.saved go 8 (by decide)).trans wt.parent⟩,fun j _ => congrFun mem j⟩

end GraphAlgorithms.Congestion.Network.Traversal
