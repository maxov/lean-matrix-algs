import Algorithms.Graph.FairFlow.PlayGame

/-! Split a regional mask into a single matching update and a trim.
Initial game storage can be implicit. Only the update and trim need
to understand the representation of a position. -/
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

abbrev GameMemory (V : Type) [Fintype V] :=
  List (V → V) → Layout (Fintype.card V) → Finset V → ℕ → Position V → (ℕ → ℕ ⊕ ℝ) → Prop

variable {I : GameMemory V} {finish : Block} {F : ℕ}

structure RoundStep (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ)
    (I : GameMemory V) (game : Block) : Prop where
  scratch : ∀ ps l A i y (d u : D), I ps l A i y d.mem →
    Kernel.Outside d u l.tmp A.card → I ps l A i y u.mem
  step : letI : FairRoutine V E := computedRoutine b
    ∀ ps l (x : Region V b (confidence b b)) xs ys (r : Fin (gameRounds b (confidence b b))) y d,
      RoundFrame G order q a w endAt ps l x xs ys r.val d → I ps l x.vertices r.val y d.mem →
      G.Legal (last id ps) x.vertices (conductance b) (gameRounds b (confidence b b)) r.val y →
      ∀ ε, OutputsSlice d.mem l.tmp (column x.vertices (projection initial ε)) →
      ∃ u, ExecWithin w game d u (H*G.regionCharge b (confidence b b) x) ∧
        RoundFrame G order q a w endAt ps l x xs ys r.val u ∧
        I ps l x.vertices (r.val+1) (G.policy ps b (confidence b b) x.vertices y ε) u.mem ∧
        Preserved l endAt d u

structure Updates (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ)
    (I : GameMemory V) (game : Block) : Prop extends RoundStep G order b q a w H endAt I game where
  start : ∀ ps l (A : Finset V) mem, I ps l A 0 (.start A) mem

def Trims (G : Network V E) (order : Fin m ≃ E) (b q a w F endAt : ℕ)
    (I : GameMemory V) (finish : Block) :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ps l (x : Region V b (confidence b b)) xs ys y d,
    let rounds := gameRounds b (confidence b b)
    RoundFrame G order q a w endAt ps l x xs ys rounds d → I ps l x.vertices rounds y d.mem →
    G.Legal (last id ps) x.vertices (conductance b) rounds rounds y →
    ∃ u, ExecWithin w finish d u (F*G.regionCharge b (confidence b b) x) ∧
      Active l (Fintype.equivFin V) x xs ys u ∧ Weighed G ps x u ∧
      u.regs 6 = .inl l.mask ∧
      (∀ v ∈ x.vertices, u.mem (l.mask+((Fintype.equivFin V) v).val) =
        .inr (if v ∈ G.trim ps b x.vertices (x.vertices \ y.active) then 1 else 0)) ∧
      Preserved l endAt d u

def matchRegion (game finish : Block) := locateDraw.seq ((playGame game).seq finish)

def matchCost (b H F : ℕ) := 20+(gameRounds b (confidence b b)*(H+15)+2+F)

def WithBackground (P : Background V) (I : GameMemory V) : GameMemory V :=
  fun ps l A i y mem => I ps l A i y mem ∧ P ps mem

theorem Trims.withBackground (P : Background V) (h : Trims G order b q a w F endAt I finish) :
    Trims G order b q a w F endAt (WithBackground P I) finish := by
  intro ps l x xs ys y d rounds fr state
  exact h ps l x xs ys y d fr state.1

theorem RoundStep.runWith {P : Background V} (stable : StableAbove P endAt)
    (updates : RoundStep G order b q a w H endAt I game)
    (trim : Trims G order b q a w F endAt (WithBackground P I) finish) :
    MaskFor G b w (T*(H+15)+2+F) endAt ((playGame game).seq finish)
      (fun ps l x s => Located G order q a w endAt ps l x s ∧
        WithBackground P I ps l x.vertices 0 (.start x.vertices) s.mem) := by
  let _ : FairRoutine V E := computedRoutine b
  rintro ps l d A u xs ys s x ⟨h,init,extra⟩ act wt
  have fr : RoundFrame G order q a w endAt ps l x xs ys 0 s :=
    ⟨h.toCall,h.toPositioned,act,wt⟩
  obtain ⟨t,run,out,inv,legal,safe⟩ := fr.play (I := I ps l A) (game := game) (H := H)
    init (updates.scratch ps l A)
    (fun r y v f st ok => updates.step ps l x xs ys r y v f st ok _)
  obtain ⟨z,last,ready,price,base,mask,keep⟩ := trim ps l x xs ys _ t out
    ⟨inv,stable ps _ _ extra (fun j hj => safe j (.inr hj))⟩ legal
  refine ⟨z,(run.seq last).mono ?_,ready,price,⟨base,mask⟩,fun j hj => (keep j hj).trans (safe j hj)⟩
  have pos : 1 ≤ G.regionCharge b K x := Nat.succ_pos _
  rw [Nat.add_mul _ F,Nat.add_mul (T*(H+15)),Nat.mul_assoc T]
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (Nat.le_mul_of_pos_right _ pos)
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem RoundStep.run (updates : RoundStep G order b q a w H endAt I game)
    (trim : Trims G order b q a w F endAt I finish) :
    MaskFor G b w (T*(H+15)+2+F) endAt ((playGame game).seq finish)
      (fun ps l x s => Located G order q a w endAt ps l x s ∧
        I ps l x.vertices 0 (.start x.vertices) s.mem) := by
  intro ps l d A u xs ys s x h
  exact updates.runWith (P := fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (trim.withBackground _) ps l d A u xs ys s ⟨h.1,h.2,trivial⟩

theorem LocalMask.of_rounds (updates : Updates G order b q a w H endAt I game)
    (trim : Trims G order b q a w F endAt I finish) :
    LocalMask G order b q a w (matchCost b H F) endAt (matchRegion game finish) := by
  apply LocalMask.of_located
  intro ps l d A u xs ys s x h act wt
  exact updates.toRoundStep.run trim ps l d A u xs ys s ⟨h,updates.start ps l A s.mem⟩ act wt

end GraphAlgorithms.Congestion.Network.Traversal
