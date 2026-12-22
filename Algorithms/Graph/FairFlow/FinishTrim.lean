import Algorithms.Graph.FairFlow.ExpandFlags
import Algorithms.Graph.FairFlow.StartTrim

/-! The pruning and fair-cut routine can return compact flags.
Only the final scatter addresses the traversal's global mask. -/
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

def CompactTrims (G : Network V E) (order : Fin m ≃ E) (b q a w F endAt : ℕ)
    (I : GameMemory V) (finish : Block) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys y d,
    let rounds := gameRounds b (confidence b b)
    RoundFrame G order q a w endAt ps l x xs ys rounds d → I ps l x.vertices rounds y d.mem →
    G.Legal (last id ps) x.vertices (conductance b) rounds rounds y →
    ∃ u r, ExecWithin w finish d u (F*G.regionCharge b (confidence b b) x) ∧
      Active l (Fintype.equivFin V) x xs ys u ∧ Weighed G ps x u ∧
      u.regs 3 = .inl (Fintype.card V) ∧ u.regs 6 = .inl r ∧ l.tmp ≤ r ∧
      r+x.vertices.card ≤ endAt ∧ OutputsSlice u.mem r
        (flags x.vertices (G.trim ps b x.vertices (x.vertices \ y.active))) ∧
      Preserved l endAt d u

theorem CompactTrims.prependStep {P Q : GameMemory V} {prep : Block} {F : ℕ}
    (h : CompactTrims G order b q a w H endAt Q game)
    (step : TrimPrep G order b q a w F endAt P Q prep) :
    CompactTrims G order b q a w (F+H) endAt P (.seq prep game) := by
  intro ps l x xs ys y d rounds frame data legal
  obtain ⟨v,go,f,ready,keep⟩ := step ps l x xs ys y d frame data legal
  obtain ⟨u,r,run,act,wt,size,ptr,lo,hi,values,safe⟩ := h ps l x xs ys y v f ready legal
  exact ⟨u,r,(go.seq run).mono (by rw [Nat.add_mul]),act,wt,size,ptr,lo,hi,values,
    fun j hj => (safe j hj).trans (keep j hj)⟩

theorem CompactTrims.prepend {P Q : GameMemory V} {prep : Block} {F : ℕ}
    (h : CompactTrims G order b q a w H endAt Q game)
    (step : ∀ ps l (x : Region V b (confidence b b)) xs ys y d,
      RoundFrame G order q a w endAt ps l x xs ys (gameRounds b (confidence b b)) d →
      P ps l x.vertices (gameRounds b (confidence b b)) y d.mem →
      ∃ u, ExecWithin w prep d u (F*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G order q a w endAt ps l x xs ys (gameRounds b (confidence b b)) u ∧
        Q ps l x.vertices (gameRounds b (confidence b b)) y u.mem ∧ Preserved l endAt d u) :
    CompactTrims G order b q a w (F+H) endAt P (.seq prep game) := by
  apply h.prependStep
  intro ps l x xs ys y d rounds frame data _
  exact step ps l x xs ys y d frame data

theorem CompactTrims.expand {I : GameMemory V} (h : CompactTrims G order b q a w H endAt I game) :
    Trims G order b q a w (H+8) endAt I (.seq game expandFlags) := by
  let _ : FairRoutine V E := computedRoutine b
  intro ps l x xs ys y d rounds frame data legal
  obtain ⟨u,r,go,act,wt,size,ptr,low,hi,values,safe⟩ := h ps l x xs ys y d frame data legal
  obtain ⟨t,run,out,bits,rest⟩ := expandFlags_spec _ _ act.data.one act.len size act.data.src
    act.data.tmp ptr act.data.active low (hi.trans_lt frame.room) act.data.head.1 values
  have le := frame.toCall.bounds.2.2.2.bounds
  have tmp : l.tmp = l.mask+N := rfl
  have := G.induced_size x.vertices
  exact ⟨t,(go.seq run).mono (by rw [Nat.add_mul,regionCharge]; omega),
    act.retain (Frame.savedList run _ (by decide)) (fun i _ hi => rest i (.inl hi)),
    ⟨(Frame.saved run 15 (by decide)).trans wt.depth,
      (Frame.saved run 11 (by decide)).trans wt.zero,(Frame.saved run 8 (by decide)).trans wt.parent⟩,
    out,bits,fun i hi => (rest i (by omega)).trans (safe i hi)⟩

def trimGame (finish : Block) := startTrim.seq (.seq finish expandFlags)

theorem CompactTrims.finish (h : CompactTrims G order b q a w H endAt (Supplied G) game)
    (space : bound (top+N+N) N b+roundRegs.length+N ≤ endAt) :
    Trims G order b q a w (91+(H+8)) endAt (represented G endAt) (trimGame game) :=
  h.expand.supplied space

end GraphAlgorithms.Congestion.Network.Traversal
