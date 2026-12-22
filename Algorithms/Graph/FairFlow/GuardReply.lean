import Algorithms.Graph.FairFlow.TestMass

/-! The reply program is invoked only on legal, non-stopped positions.
The caller supplies both the projection and the root weight vector. -/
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

def LiveReplies (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ) (game : Block)
    (P : Background V := fun _ _ => True) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys (r : Fin (gameRounds b (confidence b b))) y d,
    RoundFrame G order q a w endAt ps l x xs ys r.val d → P ps d.mem →
    represented G endAt ps l x.vertices r.val y d.mem →
    G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) r.val y →
    ¬G.stopped (last id ps) x.vertices y.active →
    d.regs 10 = .inr (∑ v ∈ y.active, G.rootWeight (last id ps) x.vertices v) →
    ∀ j, d.mem l.header = .inl j → l.layers ≤ j → j+x.vertices.card ≤ endAt →
      OutputsSlice d.mem j (charges G (last id ps) x.vertices) →
    ∀ ε, OutputsSlice d.mem l.tmp (column x.vertices (projection y.rows ε)) →
      ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G order q a w endAt ps l x xs ys r.val u ∧
        represented G endAt ps l x.vertices (r.val+1)
          (G.policy ps b (confidence b b) x.vertices y ε) u.mem ∧ Preserved l endAt d u

def guardReply (game : Block) := testMass.seq (.branch (.test .lt ![9,10]) game .skip)

theorem LiveReplies.guarded {P : Background V} (reply : LiveReplies G order b q a w H endAt game P)
    (stable : StableAbove P endAt) :
    Replies G order b q a w (H+76) endAt (guardReply game) P := by
  let _ : FairRoutine V E := computedRoutine b
  intro ps l x xs ys r y d ready extra state legal ε vec
  obtain ⟨t,go,frame,rate,amount,stored,same,j,atPtr,le,fit,weights⟩ :=
    ready.test r.isLt legal.subset state
  have test := lt_eval w rate amount
  have safe : Preserved l endAt d t := by
    have := ready.toCall.bounds
    have := ready.toCall.bounds.2.2.2.bounds
    exact fun i g => same i (by omega)
  have budget : 38*G.regionSize x.vertices+74 + (H*G.regionCharge b K x+2) ≤
      (H+76)*G.regionCharge b K x := by rw [Nat.add_mul,regionCharge]; omega
  by_cases stop : G.stopped (last id ps) x.vertices y.active
  · have no := test.trans (congrArg some (decide_eq_false (not_lt.mpr (stopped_iff.mp stop))))
    have keep : G.policy ps b K x.vertices y ε = y := by simp [policy,transition,stop]
    rw [keep]
    exact ⟨t,(go.seq ⟨2,by omega,.branch_neg no .skip⟩).mono budget,frame,stored.later,safe⟩
  have yes := test.trans (congrArg some (decide_eq_true (lt_of_not_ge (mt stopped_iff.mpr stop))))
  have current : OutputsSlice t.mem l.tmp (column x.vertices (projection y.rows ε)) := by
    apply Algebraic.Record.keepSlice vec
    intro i _ hi
    rw [column_length] at hi
    have cap : l.tmp+N = l.limit := rfl
    have := card_le_univ x.vertices
    exact same i (by omega)
  obtain ⟨u,⟨k,cost,run⟩,after,next,rest⟩ :=
    reply ps l x xs ys r y t frame (stable ps _ _ extra (fun k hk => safe k (.inr hk)))
      stored legal stop amount j atPtr le fit weights ε current
  exact ⟨u,(go.seq ⟨k+1,by omega,.branch_pos yes run⟩).mono budget,after,next,
    fun i h => (rest i h).trans (safe i h)⟩

end GraphAlgorithms.Congestion.Network.Traversal
