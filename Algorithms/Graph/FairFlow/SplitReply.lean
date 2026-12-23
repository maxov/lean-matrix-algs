import Algorithms.Graph.FairFlow.GuardReply
import Algorithms.Graph.FairFlow.MatchInput
import Algorithms.Graph.Congestion.SplitRounds

/-! The matching routine receives the computed side and the unchanged
game data. Its price excludes the weighted split and mass test. -/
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

def splitPrice (b : ℕ) := 21*(b+7)+76

omit [DecidableEq E] in
theorem split_cost (g : G.Input b) (ne : 0 < x.vertices.card) :
    Tournament.maskedTime x.vertices.card+67 ≤ splitPrice b*G.regionCharge b K x := by
  have bound := g.split_time (A := x.vertices) (Subset.refl _) ne
  have := G.induced_size x.vertices
  rw [Tournament.maskedTime,splitPrice,regionCharge,Nat.add_mul,Nat.mul_add]
  omega

def SplitReplies (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ) (game : Block)
    (P : Background V := fun _ _ => True) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys (r : Fin (gameRounds b (confidence b b))) y d,
    RoundFrame G order q a w endAt ps l x xs ys r.val d → P ps d.mem →
    represented G endAt ps l x.vertices r.val y d.mem →
    G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) r.val y →
    ¬G.stopped (last id ps) x.vertices y.active →
    ∀ j, d.mem l.header = .inl j → l.layers ≤ j →
      j+x.vertices.card+sideSpace x.vertices.card ≤ endAt →
      d.regs 22 = .inl (j+x.vertices.card) →
      OutputsSlice d.mem j (charges G (last id ps) x.vertices) →
    ∀ ε, OutputsSlice d.mem l.tmp (column x.vertices (projection y.rows ε)) →
      OutputsSlice d.mem (sideStart j x.vertices.card)
        (flags x.vertices (gameSide y.active (G.rootWeight (last id ps) x.vertices)
          (projection y.rows ε))) →
      ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G order q a w endAt ps l x xs ys r.val u ∧
        represented G endAt ps l x.vertices (r.val+1)
          (G.policy ps b (confidence b b) x.vertices y ε) u.mem ∧ Preserved l endAt d u

def SideRoom (G : Network V E) (b start endAt : ℕ) :=
  ∀ (l : Layout (Fintype.card V)) (A : Finset V) (ls : G.Stack A),
    l.limit ≤ bound start (Fintype.card V) b → ls.length ≤ gameRounds b (confidence b b) →
    l.layers+(COO.Chain.cells (operator A) ls).length+A.card+sideSpace A.card ≤ endAt

/-- Any current history leaves room for the split, including when the
caller reserved a smaller limit for it than for the rest of the game. -/
theorem SideRoom.atCursor {dst j : ℕ} (room : SideRoom G b (top+N+N) dst)
    (frame : live i s) (lt : i < T)
    (stored : StoredLayers G l x.vertices y i endAt s.mem) (ptr : s.mem l.header = .inl j) :
    j+x.vertices.card+sideSpace x.vertices.card ≤ dst := by
  obtain ⟨ls,_,len,eq,_,_⟩ := stored.atCursor ptr
  rw [← eq]
  exact room l x.vertices ls frame.limit_le (len.trans lt.le)

theorem SplitReplies.live {P : Background V} (h : SplitReplies G order b q a w H endAt game P)
    (stable : StableAbove P endAt) (g : G.Input b)
    (room : SideRoom G b (top+N+N) endAt) :
    LiveReplies G order b q a w (splitPrice b+H) endAt (.seq chooseSide game) P := by
  let _ : FairRoutine V E := computedRoutine b
  intro ps l x xs ys r y d frame extra state legal stop _ j ptr lo _ weights ε proj
  have fit := room.atCursor frame r.isLt state.1 ptr
  obtain ⟨v,go,ready,base,out,safe⟩ := frame.split r.isLt _ _ legal.subset stop ptr lo fit state.2 weights proj
  have input : MatchInput G endAt ps l x.vertices r.val y j ε d.mem :=
    ⟨state,ptr,lo,fit,weights,proj⟩
  have nextInput := input.keep (other := v.mem) fun i hi => safe i (.inl hi)
  obtain ⟨u,run,next,after,mem⟩ := h ps l x xs ys r y v ready
    (stable ps _ _ extra (fun k hk => safe k (by omega))) nextInput.state legal stop j
    nextInput.ptr lo fit base nextInput.weights ε nextInput.keys out
  have layer : l.layers = l.limit+savedRound.length+1 := rfl
  have le := frame.toCall.bounds.2.2.2.bounds
  have price := split_cost (x := x) g frame.toCall.vertices.1
  exact ⟨u,(go.seq run).mono (by rw [Nat.add_mul]; omega),next,after,fun i hi =>
    (mem i hi).trans (safe i (by omega))⟩

end GraphAlgorithms.Congestion.Network.Traversal
