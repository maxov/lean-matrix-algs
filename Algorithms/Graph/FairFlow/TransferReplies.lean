import Algorithms.Graph.FairFlow.GameCandidate
import Algorithms.Graph.FairFlow.NewLayer
import Algorithms.Graph.FairFlow.ProduceLayer

/-! Reduce matching replies to the computed cut and the local transfers.
The caller handles all changes to the history and active set. -/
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
variable {P : MatchMemory V} {writer : Block} {F : ℕ}

def CandidateData (G : Network V E) (b : ℕ) (ps : List (V → V)) (A W L : Finset V)
    (cut dest : ℕ) (mem : ℕ → ℕ ⊕ ℝ) :=
  ∃ nn, let z := gameResult G b ps A W L nn
        OutputsSlice mem cut (flags A (leaves z.1)) ∧
          OutputsSlice mem dest (localCells A
            (transfersIn G (last id ps) A W L (conductance b) z.1 z.2))

def TransferReplies (G : Network V E) (order : Fin m ≃ E) (b q a w H r endAt : ℕ)
    (P : MatchMemory V) (game : Block) :=
  ∀ ps l (x : Region V b (confidence b b)) xs ys (i : Fin (gameRounds b (confidence b b))) y j ε d,
    RoundFrame G order q a w endAt ps l x xs ys i.val d →
    G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) i.val y →
    ¬G.stopped (last id ps) x.vertices y.active →
    MatchReady G endAt P ps l x.vertices i.val y j ε d →
      ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G order q a w endAt ps l x xs ys i.val u ∧
        CandidateData G b ps x.vertices y.active
          (gameSide y.active (G.rootWeight (last id ps) x.vertices) (projection y.rows ε))
          l.tmp (r+roundRegs.length) u.mem ∧
        ∀ k, (k < l.tmp ∨ l.limit ≤ k) → k < j+x.vertices.card ∨ endAt ≤ k → u.mem k = d.mem k

def TransferRoom (G : Network V E) (b start r endAt : ℕ) :=
  ∀ (l : Layout (Fintype.card V)) (A : Finset V) (ls : G.Stack A),
    l.limit ≤ bound start (Fintype.card V) b → ls.length < gameRounds b (confidence b b) →
    ∀ z, z ≤ G.regionSize A →
      l.layers+(COO.Chain.cells (operator A) ls).length+3*(2*z+A.card)+3+A.card ≤ r ∧
        r+roundRegs.length+(3*z+3) ≤ endAt

theorem TransferReplies.layers
    (reply : TransferReplies G order b q a w H r endAt P game)
    (fit : TransferRoom G b (top+N+N) r endAt)
    (write : LayerWriter V w F r endAt writer) :
    ProducesLayers G order b q a w (H+(2*F+76)) endAt P (.seq game (newLayer r writer)) := by
  let _ : FairRoutine V E := computedRoutine b
  intro ps l x xs ys i y j ε d h legal stop data
  obtain ⟨v,run,fr,⟨nn,cut,transfers⟩,same⟩ := reply ps l x xs ys i y j ε d h legal stop data
  have bp := Nat.zero_lt_of_lt h.level
  have g : G.Game (last id ps) x.vertices (conductance b) T :=
    ⟨h.positive,(parameters bp K).1,by exact_mod_cast gameRounds_ge bp K⟩
  obtain ⟨act,update⟩ := game_candidate h.ok.2.1 g legal.subset stop ε nn
  obtain ⟨ls,k,_,len,addr,eq,_,_⟩ := data.1.state.1.stored
  rw [show k = j from Sum.inl.inj (addr.symm.trans data.1.ptr)] at eq
  obtain ⟨space,room⟩ := fit l x.vertices ls (by rw [fr.layoutEq]; exact fits_level _ fr.level)
    (len.trans_lt i.isLt) _ (update.size.trans (G.induced_size x.vertices))
  rw [eq] at space
  have lo := data.1.lo
  have hd : l.header = l.limit+savedRound.length := rfl
  have layer : l.layers = l.header+1 := rfl
  have le := fr.toCall.bounds.2.2.2.bounds
  have weights : OutputsSlice v.mem j (charges G (last id ps) x.vertices) := by
    apply Algebraic.Record.keepSlice data.1.weights
    intro k hk gk
    rw [charges,← column_eq,column_length] at gk
    exact same k (by omega) (.inl gk)
  obtain ⟨t,go,ready,out,old,safe⟩ := fr.newLayer i.isLt write update act
    ((same l.header (by omega) (by omega)).trans data.1.ptr) lo space
    (by rw [localCells_length]; exact room)
    (flags_keep data.1.state.2 fun k hk => same k (.inl hk) (by omega)) cut weights transfers
  exact ⟨t,(run.seq go).mono (by rw [← Nat.add_mul]),ready,out,
    fun k hk gk => (old k hk gk).trans (same k (by omega) (by omega)),
    fun k hk => (safe k hk).trans (same k (by omega) (by omega))⟩

end GraphAlgorithms.Congestion.Network.Traversal
