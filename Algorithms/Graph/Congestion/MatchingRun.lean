import Algorithms.Foundations.Probability.Trajectory
import Algorithms.Graph.Congestion.Theory.Meter
import Algorithms.Graph.Congestion.EngineRaw

/-! Charge the signed extraction program used by each active round.
The encoded input uses global addresses. Only the live local records
enter the bound on the number of instructions. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC Classical MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (P : V → V) (A W L : Finset V) (φ : ℝ)
  (S : Finset (V ⊕ Option Bool)) (j : E ⊕ Option Bool × V → ℝ)

def MatchingRun (xs : List (Shipment V)) (cost : ℕ) :=
  let l := Extractor.layout (pathWidth V) (Fintype.equivFin V).toEmbedding
    (Fintype.equivFin E).toEmbedding
  let U := W \ leaves S
  let d := G.rootWeight P A
  let f := fun i => 1/(12*φ) * G.starFlow A S j i
  Cslib.GenericRAM.ExecutesSlice (M := Cslib.GenericRAM.Algebraic.real)
    (Extractor.width V E) (Extractor.sparseProgram.program 64)
    (Extractor.sparseEntry (G.induced A) l (pathWidth V) (leftMass U L d) (masked (U \ L) d) f)
    (Extractor.result l xs) cost

variable {G P A W L φ S j} {b k : ℕ} {ε : ℝ}
  {nn : ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v}

theorem Fair.forest_price
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (g : G.Input b) (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A)
    (pos : 1 ≤ G.regionSize A) :
    let U := W \ leaves S
    let d := G.rootWeight P A
    let f := fun i => 1/(12*φ) * G.starFlow A S j i
    Extractor.sparseCost (G.induced A) (leftMass U L d) (masked (U \ L) d) f ≤
      forestRate b*G.regionSize A := by
  obtain ⟨covers,nb,nw,load⟩ := h.game_supply he small hp sub
  obtain ⟨_,_,_,count,_,_⟩ := h.game_matching he small hp sub
  have size : pathWidth V ≤ b := by
    have t := g.order_bound univ
    rw [card_univ] at t
    unfold pathWidth; split
    · exact Nat.zero_le _
    exact t
  have num : (G.gameTransfers P A W L φ S j).charge ≤ 3*G.regionSize A := by
    apply count.trans
    have := G.induced_size A
    omega
  have inputs := game_support L (G.rootWeight P A)
    (show W \ leaves S ⊆ A from sdiff_subset.trans sub) load
  refine (Extractor.sparse_time g.pos size num (fastExtract_spec covers nb nw).2.2.2 ?_).trans ?_
  · unfold pending
    have := G.induced_size A
    omega
  rw [forestRate,add_mul,mul_right_comm 61664]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ pos) _


theorem Fair.matching_run
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (g : G.Input b) (he : 0 ≤ ε) (small : ε ≤ 1) (hp : 0 < φ) (sub : W ⊆ A)
    (pos : 1 ≤ G.regionSize A) :
    ∃ cost, G.MatchingRun P A W L φ S j (G.gameTransfers P A W L φ S j).entries cost ∧
      cost ≤ forestRate b*G.regionSize A := by
  obtain ⟨covers,nb,nw,_⟩ := h.game_supply he small hp sub
  obtain ⟨cost,run,bound⟩ := Extractor.sparse_spec (Fintype.equivFin _).toEmbedding
    (Fintype.equivFin _).toEmbedding covers nb nw
  exact ⟨cost,run,bound.trans (h.forest_price g he small hp sub pos)⟩

variable [FairRoutine V E] (G) (ps : List (V → V)) (b k A)

/-- The output is the sparse stream used to complete the actual reply. -/
def ExtractRound (s : Position V) (a : V → Bool) (cost : ℕ) :=
  let P := last id ps
  let W := s.active
  let p := projection s.rows a
  let T := gameRounds b k
  let ε := tolerance T
  let φ := conductance b
  if G.stopped P A W then cost = 0 else
    ∃ h : G.Game P A φ T,
      let L := (splitMeter W (masked W (G.rootWeight P A)) (masked W p)).1.2
      let fair := FairRoutine.solve G ps A (G.gameSpokes P A W L ε φ)
        (G.game_nonneg P A W L h.params.1.le h.hp.le)
        (1+ε) (by linarith [h.params.1]) (by linarith [h.params.2.1])
      let U := W \ leaves fair.val.1
      ∃ xs, G.MatchingRun P A W L φ fair.val.1 fair.val.2 xs cost ∧
        xs.length ≤ G.regionSize A ∧
        (G.reply P A φ T ps W p).1 =
          (U,completeMatching (masked U (G.rootWeight P A)) (shipments xs))

def ExtractRuns (t : Draw V b k) :=
  Charged (G.policy ps b k A) (G.ExtractRound A b k ps) (gameRounds b k) (.start A) t

variable {G ps b k A}

theorem Input.extract_runs (g : G.Input b)
    (game : G.Game (last id ps) A (conductance b) (gameRounds b k)) (t : Draw V b k) :
    ∃ cost, G.ExtractRuns A b k ps t cost ∧
      cost ≤ gameRounds b k*(forestRate b*G.regionSize A) := by
  have pos : 1 ≤ G.regionSize A := by
    have ne : 0 < A.card := card_pos.mpr (ne_empty_iff_nonempty.mp
      (fun eq => by have := game.pos; simp [eq,weight] at this))
    have := G.induced_size A
    omega
  apply charged_le (I := G.Legal (last id ps) A (conductance b) (gameRounds b k)) _ game.start
  intro i s legal a
  refine ⟨(game.transition ps).stable game i s legal a,?_⟩
  let P := last id ps
  let p := projection s.rows a
  let ε := tolerance (gameRounds b k)
  let φ := conductance b
  let W := s.active
  by_cases stop : G.stopped P A W
  · exact ⟨0,by unfold ExtractRound; dsimp only; rw [ite_eq_left stop],Nat.zero_le _⟩
  have mass : 0 < ∑ v ∈ W, G.rootWeight P A v := by linarith [game.mass stop,game.pos]
  let L := (splitMeter W (masked W (G.rootWeight P A)) (masked W p)).1.2
  let fair := FairRoutine.solve G ps A (G.gameSpokes P A W L ε φ)
    (G.game_nonneg P A W L game.params.1.le game.hp.le)
    (1+ε) (by linarith [game.params.1]) (by linarith [game.params.2.1])
  have small := game.params.2.1.trans (by norm_num : (1:ℝ)/18 ≤ 1)
  obtain ⟨cost,run,le⟩ := fair.property.matching_run g game.params.1.le small game.hp legal.subset pos
  have len := (fair.property.game_matching game.params.1.le small game.hp legal.subset).2.2.2.2.2
  refine ⟨cost,?_,le⟩
  unfold ExtractRound
  dsimp only
  rw [ite_eq_right stop]
  refine ⟨game,_,run,len.trans (G.induced_size A),?_⟩
  rw [reply,dite_eq_left ⟨game,legal.subset,mass⟩]
  rfl

end GraphAlgorithms.Congestion.Network
