import Algorithms.Graph.FairFlow.RoundFrame
import Algorithms.Machine.RAM.PlayIndexed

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

def playGame (game : Block) : Block :=
  .loop (belowLength 0 21) (.seq roundSigns (.seq game advanceDraw))

omit [FairRoutine V E] in
theorem Call.gameParams (h : Call G order q a w endAt ps l x s) :
    G.Game (last id ps) x.vertices (conductance b) T := by
  have pos := Nat.zero_lt_of_lt h.level
  exact ⟨h.positive,(parameters pos K).1,by exact_mod_cast gameRounds_ge pos K⟩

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
  have g := h.toCall.gameParams
  have start : P 0 (.start x.vertices) s := ⟨h,init,g.start,fun _ _ => rfl⟩
  obtain ⟨t,go,out,stored,legal,safe⟩ := playIndexed (w := w) (c := belowLength 0 21)
    (body := .seq roundSigns (.seq game advanceDraw)) (b := (11+H)*price+2) strategy
    (x.draws ⟨0,h.remaining⟩) P (fun _ _ _ _ fr => fr.1.guard) (by
      rintro r y d ⟨fr,st,legal,keep⟩
      obtain ⟨v,read,vec,ready,away,saved⟩ := fr.read r
      obtain ⟨u,run,after,next,rest⟩ := step r y v ready (scratch _ _ d v st away) legal vec
      obtain ⟨z,advance,last,mem⟩ := after.advance r.isLt
      have ok := (g.transition ps).stable g r.val y legal (x.draws ⟨0,h.remaining⟩ r)
      refine ⟨z,(read.seq (run.seq advance.within)).mono ?_,last,by rw [mem]; exact next,ok,
        fun j hj => (congrFun mem j).trans ((rest j hj).trans ((saved j hj).trans (keep j hj)))⟩
      rw [Nat.add_mul]
      omega) start
  exact ⟨t,go,out,stored,legal,safe⟩

end GraphAlgorithms.Congestion.Network.Traversal
