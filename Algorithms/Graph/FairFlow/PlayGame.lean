import Algorithms.Graph.FairFlow.RoundFrame
import Computation.RAM.PlayIndexed

/-! Run all matching rounds using the current draw. The game representation
is free to keep sparse layers and the active vertex mask in memory. -/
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
variable {I : ℕ → Position V → (ℕ → ℕ ⊕ ℝ) → Prop} [FairRoutine V E]
local notation "strategy" => G.policy ps b (confidence b b) x.vertices
local notation "price" => G.regionCharge b (confidence b b) x
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys

def playRound (game : Block) : Block :=
  .seq roundSigns (.seq game advanceDraw)

def playGame (game : Block) : Block :=
  .loop (belowLength 0 21) (playRound game)

omit [FairRoutine V E] in
theorem Call.gameParams (h : Call G order q a w endAt ps l x s) :
    G.Game (last id ps) x.vertices (conductance b) T := by
  have pos := Nat.zero_lt_of_lt h.level
  exact ⟨h.positive,(parameters pos K).1,by exact_mod_cast gameRounds_ge pos K⟩

/-- One iteration takes its signs from the already sampled tape. Both a
live match and a stopped game consume one draw. The cursor advances only
after the new position has been recorded. The loop test is charged separately. -/
theorem RoundFrame.turn (r : Fin T) {y : Position V} (h : live r.val s)
    (stored : I r.val y s.mem)
    (legal : G.Legal (last id ps) x.vertices (conductance b) T r.val y)
    (scratch : ∀ u, I r.val y s.mem → Kernel.Outside s u l.tmp x.vertices.card → I r.val y u.mem)
    (respond : ∀ d, live r.val d → I r.val y d.mem →
      let ε := x.draws ⟨0,h.remaining⟩ r
      OutputsSlice d.mem l.tmp (column x.vertices (projection initial ε)) →
      ∃ u, ExecWithin w game d u (H*price) ∧ live r.val u ∧
        I (r.val+1) (strategy y ε) u.mem ∧ Preserved l endAt d u) :
    let next := strategy y (x.draws ⟨0,h.remaining⟩ r)
    ∃ t, ExecWithin w (playRound game) s t ((11+H)*price+2) ∧ live (r.val+1) t ∧
      I (r.val+1) next t.mem ∧ G.Legal (last id ps) x.vertices (conductance b) T (r.val+1) next ∧
      Preserved l endAt s t := by
  obtain ⟨d,read,signs,ready,away,saved⟩ := h.read r
  obtain ⟨u,run,after,next,rest⟩ := respond d ready (scratch d stored away) signs
  obtain ⟨t,advance,last,mem⟩ := after.advance r.isLt
  have g := h.toCall.gameParams
  refine ⟨t,(read.seq (run.seq advance.within)).mono ?_,last,by rw [mem]; exact next,
    (g.transition ps).stable g r.val y legal _,(saved.trans rest).afterRegs mem⟩
  rw [Nat.add_mul,Nat.add_assoc]

theorem RoundFrame.play (h : live 0 s) (init : I 0 (.start x.vertices) s.mem)
    (scratch : ∀ i y (d u : D), I i y d.mem → Kernel.Outside d u l.tmp x.vertices.card → I i y u.mem)
    (step : ∀ r : Fin T, ∀ y d, live r.val d → I r.val y d.mem →
      G.Legal (last id ps) x.vertices (conductance b) T r.val y →
      let ε := x.draws ⟨0,h.remaining⟩ r
      OutputsSlice d.mem l.tmp (column x.vertices (projection initial ε)) →
      ∃ u, ExecWithin w game d u (H*price) ∧ live r.val u ∧
        I (r.val+1) (strategy y ε) u.mem ∧ Preserved l endAt d u) :
    let z := SC.play strategy T (.start x.vertices) (x.draws ⟨0,h.remaining⟩)
    ∃ t, ExecWithin w (playGame game) s t (T*((11+H)*price+4)+2) ∧ live T t ∧
      I T z t.mem ∧ G.Legal (last id ps) x.vertices (conductance b) T T z ∧
      Preserved l endAt s t := by
  let P (i : ℕ) (y : Position V) (d : D) := live i d ∧ I i y d.mem ∧
    G.Legal (last id ps) x.vertices (conductance b) T i y ∧ Preserved l endAt s d
  refine playIndexed (w := w) (c := belowLength 0 21) (body := playRound game)
    (b := (11+H)*price+2) strategy (x.draws ⟨0,h.remaining⟩) P
    (fun _ _ _ _ fr => fr.1.guard) ?_ ⟨h,init,h.toCall.gameParams.start,fun _ _ => rfl⟩
  rintro r y d ⟨fr,st,legal,keep⟩
  obtain ⟨u,go,after,next,ok,safe⟩ := fr.turn (I := I) (H := H) (game := game) r st legal
    (scratch _ _ d) (fun v ready data => step r y v ready data legal)
  exact ⟨u,go,after,next,ok,keep.trans safe⟩

end GraphAlgorithms.Congestion.Network.Traversal
