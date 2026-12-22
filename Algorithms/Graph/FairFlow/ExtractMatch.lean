import Algorithms.Graph.FairFlow.MatchProposal
import Algorithms.Graph.FairFlow.TransferReplies

/-! The matching solver supplies the flow, cut, arc count and stride.
Only the local shipment arrays need to be written by extraction. -/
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
local notation "M" => Fintype.card E
local notation "ord" => Equiv.symm (Fintype.equivFin E)
local notation "top" => Incidences.limit a N M
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G ord q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}
open Regional SC
local notation "A₀" => x.vertices
variable {dst : ℕ}

def Extracts (G : Network V E) (b q a w H dst p endAt : ℕ) (game : Block)
    (P : Background V := tables G endAt w) :=
  ∀ ps l (x : Region V b (confidence b b)) xs ys (i : Fin (gameRounds b (confidence b b))) W L j d,
    RoundFrame G (Fintype.equivFin E).symm q a w endAt ps l x xs ys i.val d →
    W ⊆ x.vertices → L ⊆ W →
    l.layers ≤ j → j+x.vertices.card+sideSpace x.vertices.card ≤ dst →
    d.regs 22 = .inl (j+x.vertices.card) →
    OutputsSlice d.mem l.mask (flags x.vertices W) →
    OutputsSlice d.mem j (charges G (last id ps) x.vertices) →
    HasSide ps x.vertices W L j d.mem →
    MatchOutput G b ps x.vertices W L p l.tmp d → P ps d.mem →
      ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G (Fintype.equivFin E).symm q a w endAt ps l x xs ys i.val u ∧
        (∃ nn, let z := gameResult G b ps x.vertices W L nn
               OutputsSlice u.mem (dst+roundRegs.length) (localCells x.vertices
                 (transfersIn G (last id ps) x.vertices W L (conductance b) z.1 z.2))) ∧
        ∀ k, k < j+x.vertices.card ∨ endAt ≤ k → u.mem k = d.mem k

def extractMatch (p r b : ℕ) (game : Block) := (matchProposal p r b).seq game

theorem Extracts.transfersWith {P : Background V}
    (run : Extracts G b q a w H dst p endAt game P)
    (stable : StableAbove P endAt)
    (table : ∀ ps mem, P ps mem → TestTables G ps endAt w mem)
    (g : G.Input b) (room : SideRoom G b (top+N+N) dst)
    (sep : dst ≤ p) (space : p+3+proposalSpace N M b ≤ endAt) :
    TransferReplies G ord b q a w (matchRate b+H) dst endAt
      (MatchWith P (HasCaps G b)) (extractMatch p endAt b game) := by
  intro ps l x xs ys i y j ε d fr legal _ ready
  let L := gameSide y.active (G.rootWeight (last id ps) x.vertices) (projection y.rows ε)
  obtain ⟨input,ptr,caps⟩ := ready
  obtain ⟨ls,k,_,len,addr,eq,_,_⟩ := input.state.1.stored
  rw [show k = j from Sum.inl.inj (addr.symm.trans input.ptr)] at eq
  have fit := room l x.vertices ls (by rw [fr.layoutEq]; exact fits_level _ fr.level)
    (len.trans i.isLt.le)
  rw [eq] at fit
  obtain ⟨v,go,frame,base,out,side,keep⟩ := fr.matchProposal g i.isLt.le ptr
    ⟨caps.1,table _ _ caps.2⟩ input.lo
    (fit.trans sep) space
  have lo := input.lo
  have layer : l.layers = l.limit+10+1 := rfl
  have lim : l.tmp+N = l.limit := rfl
  have act := flags_keep input.state.2 (fun k hk => keep k (.inl hk) (by omega))
  have weights := Algebraic.Record.keepSlice input.weights (other := v.mem) (by
    intro k hk hi
    rw [charges_length] at hi
    exact keep k (by omega) (.inl hi))
  obtain ⟨u,finish,last,⟨nn,data⟩,same⟩ := run ps l x xs ys i y.active L j v frame legal.subset
    (gameSide_subset ..) lo fit base act weights side out (stable _ _ _ caps.2 (by
      intro k hk
      have := input.fit
      exact keep k (by omega) (.inr hk)))
  obtain ⟨_,_,_,cut,_⟩ := out
  refine ⟨u,(go.seq finish).mono (by rw [Nat.add_mul]),last,
    ⟨nn,Algebraic.Record.keepSlice cut ?_,data⟩,
    fun k hk hx => (same k hx).trans (keep k hk hx)⟩
  intro k hk hi
  rw [flags,column_length] at hi
  have := card_le_univ x.vertices
  exact same k (by omega)

theorem Extracts.transfers (run : Extracts G b q a w H dst p endAt game)
    (g : G.Input b) (room : SideRoom G b (top+N+N) dst)
    (sep : dst ≤ p) (space : p+3+proposalSpace N M b ≤ endAt) :
    TransferReplies G ord b q a w (matchRate b+H) dst endAt
      (TableCaps G b endAt w) (extractMatch p endAt b game) :=
  run.transfersWith tables_stable (fun _ _ h => h) g room sep space

end GraphAlgorithms.Congestion.Network.Traversal
