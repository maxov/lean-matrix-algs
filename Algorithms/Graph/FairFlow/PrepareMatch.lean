import Algorithms.Graph.FairFlow.SplitReply

/-! A matching reply may be preceded by several preparation steps.
Each step establishes the memory predicate for its successor and keeps
the data needed to record a new layer. -/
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

abbrev MatchMemory (V : Type) :=
  List (V → V) → Finset V → Finset V → Finset V → ℕ → (ℕ → ℕ ⊕ ℝ) → Prop

def HasSide : MatchMemory V :=
  fun _ A _ L j mem => OutputsSlice mem (sideStart j A.card) (flags A L)

def MatchReady (G : Network V E) (endAt : ℕ) (P : MatchMemory V) (ps : List (V → V))
    (l : Layout (Fintype.card V)) (A : Finset V) (i : ℕ) (y : Position V)
    (j : ℕ) (ε : V → Bool) (d : D) :=
  MatchInput G endAt ps l A i y j ε d.mem ∧ d.regs 22 = .inl (j+A.card) ∧
    P ps A y.active (gameSide y.active (G.rootWeight (last id ps) A) (projection y.rows ε)) j d.mem

def MatchingReplies (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ)
    (P : MatchMemory V) (game : Block) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys (r : Fin (gameRounds b (confidence b b))) y j ε d,
    RoundFrame G order q a w endAt ps l x xs ys r.val d →
    G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) r.val y →
    ¬G.stopped (last id ps) x.vertices y.active →
    MatchReady G endAt P ps l x.vertices r.val y j ε d →
      ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G order q a w endAt ps l x xs ys r.val u ∧
        represented G endAt ps l x.vertices (r.val+1)
          (G.policy ps b (confidence b b) x.vertices y ε) u.mem ∧ Preserved l endAt d u

def MatchWith (B : Background V) (P : MatchMemory V) : MatchMemory V :=
  fun ps A W L j mem => P ps A W L j mem ∧ B ps mem

theorem MatchingReplies.split {B : Background V}
    (h : MatchingReplies G order b q a w H endAt (MatchWith B HasSide) game) :
    SplitReplies G order b q a w H endAt game B := by
  intro ps l x xs ys r y d fr extra state legal stop j ptr lo fit base weights ε keys side
  exact h ps l x xs ys r y j ε d fr legal stop ⟨⟨state,ptr,lo,fit,weights,keys⟩,base,side,extra⟩

variable {P Q : MatchMemory V} {prep : Block} {F : ℕ}

theorem MatchingReplies.withBackground (B : Background V)
    (h : MatchingReplies G order b q a w H endAt P game) :
    MatchingReplies G order b q a w H endAt (MatchWith B P) game := by
  rintro ps l x xs ys r y j ε d fr legal stop ⟨input,base,data,_⟩
  exact h ps l x xs ys r y j ε d fr legal stop ⟨input,base,data⟩

theorem MatchingReplies.prepend (h : MatchingReplies G order b q a w H endAt Q game)
    (step : ∀ ps l (x : Region V b (confidence b b)) xs ys
        (r : Fin (gameRounds b (confidence b b))) y j ε d,
      RoundFrame G order q a w endAt ps l x xs ys r.val d →
      G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) r.val y →
      ¬G.stopped (last id ps) x.vertices y.active →
      MatchReady G endAt P ps l x.vertices r.val y j ε d →
        ∃ u, ExecWithin w prep d u (F*G.regionCharge b (confidence b b) x) ∧
          RoundFrame G order q a w endAt ps l x xs ys r.val u ∧
          MatchReady G endAt Q ps l x.vertices r.val y j ε u ∧ Preserved l endAt d u) :
    MatchingReplies G order b q a w (F+H) endAt P (.seq prep game) := by
  intro ps l x xs ys r y j ε d fr legal stop ready
  obtain ⟨v,go,f,data,keep⟩ := step ps l x xs ys r y j ε d fr legal stop ready
  obtain ⟨u,run,after,state,mem⟩ := h ps l x xs ys r y j ε v f legal stop data
  exact ⟨u,(go.seq run).mono (by rw [Nat.add_mul]),after,state,
    fun k hk => (mem k hk).trans (keep k hk)⟩

end GraphAlgorithms.Congestion.Network.Traversal
