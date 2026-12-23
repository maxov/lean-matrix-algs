import Algorithms.Graph.FairFlow.BeginGame

/-! Run a game with concrete projection storage. The reply sees the
projection of the current position. It must record the new active
column and preserve a valid history for all future projections. -/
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
variable {finish : Block} {F : ℕ}

theorem flags_keep {W : Finset V} (old : OutputsSlice s.mem l.mask (flags A W))
    (low : ∀ j, j < l.tmp → t.mem j = s.mem j) : OutputsSlice t.mem l.mask (flags A W) := by
  apply Algebraic.Record.keepSlice old
  intro j _ hj
  rw [flags,column_length] at hj
  have tmp : l.tmp = l.mask+N := rfl
  have := card_le_univ A
  exact low j (by omega)

omit [DecidableEq E] in
theorem represented.scratch (old : represented G endAt ps l A i y s.mem)
    (fr : Kernel.Outside s t l.tmp A.card) : represented G endAt ps l A i y t.mem := by
  have low : l.tmp+A.card ≤ l.limit := Nat.add_le_add_left (card_le_univ _) _
  have hd : l.header = l.limit+savedRound.length := rfl
  have first : l.layers = l.header+1 := rfl
  obtain ⟨⟨⟨ls,r,hist,len,ptr,eq,data,room⟩⟩,flags⟩ := old
  refine ⟨⟨ls,r,hist,len,(fr _ (by omega)).trans ptr,eq,
    Algebraic.Record.keepSlice data (fun j hj _ => fr j (by omega)),room⟩,
    flags_keep flags (fun j hj => fr j (.inl hj))⟩

def Replies (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ) (game : Block)
    (P : Background V := fun _ _ => True) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys (r : Fin (gameRounds b (confidence b b))) y d,
    RoundFrame G order q a w endAt ps l x xs ys r.val d → P ps d.mem →
    represented G endAt ps l x.vertices r.val y d.mem →
    G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) r.val y →
    ∀ ε, OutputsSlice d.mem l.tmp (column x.vertices (projection y.rows ε)) →
    ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
      RoundFrame G order q a w endAt ps l x xs ys r.val u ∧
      represented G endAt ps l x.vertices (r.val+1)
        (G.policy ps b (confidence b b) x.vertices y ε) u.mem ∧ Preserved l endAt d u

def replyPrice (b H : ℕ) := gameRounds b (confidence b b)*75+47+H

theorem Replies.updates {P : Background V} (reply : Replies G order b q a w H endAt game P)
    (stable : StableAbove P endAt) :
    RoundStep G order b q a w (replyPrice b H) endAt
      (WithBackground P (represented G endAt)) (.seq project game) := by
  constructor
  · rintro ps l A i y d u ⟨state,extra⟩ keep
    refine ⟨state.scratch keep,stable ps _ _ extra ?_⟩
    obtain ⟨ls,j,_,_,_,eq,_,room⟩ := state.1.stored
    have : l.layers = l.tmp+N+10+1 := rfl
    exact fun k hk => keep k (.inr (by omega))
  rintro ps l x xs ys r y d fr ⟨st,extra⟩ legal ε signs
  obtain ⟨t,run,ready,vec,stored,low,safe⟩ := st.1.replay fr ε signs
  have flags' := flags_keep st.2 low
  have bg := stable.keep extra safe
  obtain ⟨z,last,out,next,keep⟩ := reply ps l x xs ys r y t ready bg ⟨stored,flags'⟩ legal ε vec
  refine ⟨z,(run.seq last).mono ?_,out,
    ⟨next,stable.keep bg keep⟩,safe.trans keep⟩
  rw [replyPrice,Nat.add_mul _ H,Nat.add_mul (T*75) 47,Nat.mul_assoc T]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · exact Nat.mul_le_mul r.isLt.le (by unfold regionCharge; omega)
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

def withLayers (game finish : Block) :=
  locateDraw.seq (beginGame.seq ((playGame (.seq project game)).seq finish))

def layerPrice (b H F : ℕ) :=
  20+(11+(gameRounds b (confidence b b)*(replyPrice b H+15)+2+F))

theorem MaskFor.of_updates {P : Background V} (stable : StableAbove P endAt)
    (updates : RoundStep G order b q a w (replyPrice b H) endAt
      (WithBackground P (represented G endAt)) (.seq project game))
    (trim : Trims G order b q a w F endAt (WithBackground P (represented G endAt)) finish)
    (room : bound (top+N+N) N b+11+N ≤ endAt) :
    MaskFor G b w (layerPrice b H F) endAt (withLayers game finish)
      (fun ps l x d => Call G order q a w endAt ps l x d ∧ P ps d.mem) := by
  apply MaskFor.of_located
  apply (updates.run trim).prepend
  rintro ps l x xs ys s ⟨h,extra⟩ act wt
  have fr : RoundFrame G order q a w endAt ps l x xs ys 0 s :=
    ⟨h.toCall,h.toPositioned,act,wt⟩
  have fit : l.layers+x.vertices.card ≤ endAt :=
    (Nat.add_le_add (Nat.add_le_add_right fr.limit_le 11) (card_le_univ _)).trans room
  obtain ⟨t,go,out,stored,safe⟩ := fr.beginGame_spec fit
  exact ⟨t,go,⟨⟨out.toCall,out.toPositioned⟩,stored,stable.keep extra safe⟩,out.active,out.weighed,safe⟩

theorem MaskFor.of_replies {P : Background V} (stable : StableAbove P endAt)
    (reply : Replies G order b q a w H endAt game P)
    (trim : Trims G order b q a w F endAt (WithBackground P (represented G endAt)) finish)
    (room : bound (top+N+N) N b+11+N ≤ endAt) :
    MaskFor G b w (layerPrice b H F) endAt (withLayers game finish)
      (fun ps l x d => Call G order q a w endAt ps l x d ∧ P ps d.mem) :=
  MaskFor.of_updates stable (reply.updates stable) trim room

theorem LocalMask.of_replies (reply : Replies G order b q a w H endAt game)
    (trim : Trims G order b q a w F endAt (represented G endAt) finish)
    (room : bound (top+N+N) N b+11+N ≤ endAt) :
    LocalMask G order b q a w (layerPrice b H F) endAt (withLayers game finish) := by
  intro ps l d A u xs ys s x h
  exact MaskFor.of_replies (P := fun _ _ => True) (fun _ _ _ _ _ => trivial)
    reply (trim.withBackground _) room ps l d A u xs ys s ⟨h,trivial⟩

end GraphAlgorithms.Congestion.Network.Traversal
