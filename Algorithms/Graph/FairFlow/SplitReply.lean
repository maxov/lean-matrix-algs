import Algorithms.Graph.FairFlow.GuardReply
import Algorithms.Graph.FairFlow.SelectSide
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

def SplitReplies (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ) (game : Block) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys (r : Fin (gameRounds b (confidence b b))) y d,
    RoundFrame G order q a w endAt ps l x xs ys r.val d →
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

theorem SplitReplies.live (h : SplitReplies G order b q a w H endAt game) (g : G.Input b)
    (room : SideRoom G b (top+N+N) endAt) :
    LiveReplies G order b q a w (splitPrice b+H) endAt (.seq chooseSide game) := by
  let _ : FairRoutine V E := computedRoutine b
  intro ps l x xs ys r y d frame state legal stop _ j ptr lo _ weights ε proj
  obtain ⟨⟨⟨ls,k,hist,len,addr,eq,data,space⟩⟩,act⟩ := state
  have kj : k = j := Sum.inl.inj (addr.symm.trans ptr)
  rw [kj] at eq space
  have fit := room l x.vertices ls (by rw [frame.layoutEq]; exact fits_level _ frame.level)
    (len.trans r.isLt.le)
  rw [eq] at fit
  obtain ⟨v,go,ready,base,out,safe⟩ := frame.split r.isLt _ _ legal.subset stop ptr lo fit act weights proj
  have low : l.tmp+x.vertices.card ≤ l.limit := Nat.add_le_add_left (card_le_univ _) _
  have hd : l.header = l.limit+savedRound.length := rfl
  have layer : l.layers = l.header+1 := rfl
  have atPtr := (safe l.header (by omega)).trans ptr
  have stored : represented G endAt ps l x.vertices r.val y v.mem :=
    ⟨⟨ls,j,hist,len,atPtr,eq,Algebraic.Record.keepSlice data (fun i _ hi => safe i (by omega)),space⟩,
      flags_keep act (fun i hi => safe i (by omega))⟩
  have col := Algebraic.Record.keepSlice (other := v.mem) weights (by
    intro i _ hi
    rw [charges,← column_eq,column_length] at hi
    exact safe i (.inl hi))
  have keys := Algebraic.Record.keepSlice (other := v.mem) proj (by
    intro i _ hi
    rw [column_length] at hi
    exact safe i (by omega))
  obtain ⟨u,run,next,after,mem⟩ := h ps l x xs ys r y v ready stored legal stop j atPtr lo fit
    base col ε keys out
  have le := frame.toCall.bounds.2.2.2.bounds
  have price := split_cost (x := x) g frame.toCall.vertices.1
  exact ⟨u,(go.seq run).mono (by rw [Nat.add_mul]; omega),next,after,fun i hi =>
    (mem i hi).trans (safe i (by omega))⟩

end GraphAlgorithms.Congestion.Network.Traversal
