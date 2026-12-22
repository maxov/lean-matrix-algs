import Algorithms.Graph.FairFlow.Boundaries
import Algorithms.Graph.FairFlow.Theory.Fee
import Algorithms.Graph.FairFlow.BuildProgram
import Algorithms.Graph.Congestion.Work

/-! The generated hierarchy with the computed fair algorithm, automatic
address bounds and the work account for the same tape. The fee includes
weight preparation from the unweighted patterns and owners. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {b : ℕ}
open SC

theorem Input.projection_fit (g : G.Input b) :
    projectionWidth (Fintype.card V) (Fintype.card E) ≤ fairWidth b := by
  have fit := g.room univ
  rw [regionSize,records_total] at fit
  have p : 8 ≤ fairWidth b := by unfold fairWidth; omega
  rw [projectionWidth]
  apply max_le p
  apply orderDepth_le (by omega)
  rw [Nat.add_mul] at fit
  omega

variable [DecidableEq E]

open MatrixAlgorithms.COO

/-- Run the compact solver with the exact parameters of `propose`.
The acceptance threshold is supplied by the caller. -/
def ScheduledRun {I J : Type} [Fintype I] [Fintype J] (G : Network V E) (C : I → Finset V)
    (o : Layered C J) (N b : ℕ) (s t : V) :=
  let L := capacityBits b
  let Y := inverseLimit b
  ∀ a, Balance.LayoutRun G C o N b (fairWidth b) (iterations L (qualityLimit b) Y)
    L (stages L Y) s t (1/(precision L Y : ℝ)) a

theorem Dimensions.scheduledRun {I J : Type} [Fintype I] [Fintype J]
    {C : I → Finset V} {N : ℕ} {s t : V} {o : Layered C J}
    (dim : G.Dimensions C N) (pos : 0 < b) (room : 16*N < 2^fairWidth b)
    (size : (Balance.ownerCells C s o).length < Balance.stride N)
    (depth : Fintype.card J ≤ b+2) (ne : s ≠ t) : G.ScheduledRun C o N b s t := by
  have yp : 0 < inverseLimit b := by unfold inverseLimit; positivity
  exact Balance.layout_program dim (by unfold fairWidth; omega) room size depth ne
    (by unfold precision; positivity) _ _ _

omit [DecidableEq E] in
theorem Ready.owner_room {A U : Finset V} {c : Option Bool → V → ℝ}
    {nn : ∀ i v, v ∈ U → 0 ≤ c i v} {ps : List (V → V)} {K : ℝ}
    (h : G.Ready U c nn ps K ((b+4)*G.regionSize A+3))
    (len : ps.length ≤ b) (pos : 0 < G.weight (last id ps) A) :
    (Balance.ownerCells _ (hub U source) (compactLayers U (levels id ps))).length <
      Balance.stride ((b+4)*G.regionSize A+3) := by
  have ne : 0 < A.card := card_pos.mpr (ne_empty_iff_nonempty.mp (by
    intro e
    simp [e,weight] at pos))
  have r : 1 ≤ G.regionSize A := by rw [region_size]; omega
  have q := Nat.mul_le_mul_left (b+4) r
  have bound := h.size
  rw [memberships_eq,levels_length] at bound
  rw [Balance.owner_length,Fintype.card_option,Fintype.card_fin,levels_length,
    retained_card,Balance.stride]
  have small := Nat.mul_le_mul_right U.card
    (show ps.length+1+1+1 ≤ 3*(ps.length+1) by omega)
  rw [Nat.mul_assoc] at small
  rw [Nat.mul_add (ps.length+1+1+1),Nat.mul_add (ps.length+1+1+1)]
  omega

def MeasuredVisit (G : Network V E) (b : ℕ) (ps : List (V → V)) (A : Finset V) :=
  let K := oracleQuality b (confidence b b)
  let N := (b+4)*G.regionSize A+3
  G.Equipped b (confidence b b) ps A ∧ G.ComputedVisit b ps A ∧
    ∀ U c nn, G.Ready U c nn ps K N →
      let C := fun i : ↥(family U (levels id ps)) => i.val
      (G.compact U c nn).BalanceRuns C (fairWidth b) ∧
      (G.compact U c nn).BoundaryRun (costLayers C (hub U source)
        (compactLayers U (levels id ps))) (fairWidth b+b+1) b ∧
      (G.compact U c nn).ScheduledRun C (compactLayers U (levels id ps)) N b (hub U source) (hub U sink) ∧
        ∀ T d, Balance.Run (G.compact U c nn) C N (fairWidth b+6) T d ∧
          ∀ L κ, Balance.RepairRun (G.compact U c nn) C N (fairWidth b+6) T L κ d

def measuredCalls (G : Network V E) (b : ℕ) (t : Tape V b (confidence b b)) :=
  letI : FairRoutine V E := computedRoutine b
  let k := confidence b b
  During (G.advance b k) (fun s a =>
    ∀ U ∈ (G.trial s.1 b k (depth b) univ a).2, G.MeasuredVisit b s.1 U) b ([],[]) t

theorem Input.measured (g : G.Input b) {t : Tape V b (confidence b b)}
    (ok : letI : FairRoutine V E := computedRoutine b
          let k := confidence b b
          During (G.advance b k) (G.supplied b k) b ([],[]) t) :
    G.measuredCalls b t := by
  let _ : FairRoutine V E := computedRoutine b
  dsimp only at ok
  apply ok.withInvariant (I := fun i s => s.1.length = i) (i := 0) rfl
  intro i hi s len a supplied
  refine ⟨?_,by simp [advance,len]⟩
  intro U m
  have h := supplied U m
  exact ⟨h,h.computed g,fun _ _ _ ready => ⟨ready.balanceRuns g,
    ready.dimensions.seed_run (by unfold fairWidth; omega) (g.room U) _
      (by rw [Fintype.card_option,Fintype.card_fin,levels_length]; omega) _,
    ready.dimensions.scheduledRun g.pos (g.room U) (ready.owner_room (by omega) h.1)
      (by rw [Fintype.card_option,Fintype.card_fin,levels_length]; omega) (by simp [hub,source,sink]),
    fun T d => ⟨Balance.pass_program ready.dimensions (by unfold fairWidth; omega) (g.room U) T d,
      fun L κ => Balance.repair_program ready.dimensions (by unfold fairWidth; omega)
        (g.room U) T L κ d⟩⟩⟩

theorem Input.scheduled (g : G.Input b) (H : ℕ) :
    letI : FairRoutine V E := computedRoutine b
    let k := confidence b b
    risk (fun t : Tape V b k =>
      let ps := G.partitions b t
      G.Approximates ps (qualityBound b k) ∧ qualityBound b k ≤ 2^56*(b:ℝ)^7 ∧
        G.measuredCalls b t ∧ G.BoundaryRun (numberedLayers ps) (fairWidth b+b+1) b ∧
        G.BalanceRuns (testsAt ps) (fairWidth b) ∧
        (∀ T d, Balance.Run G (testsAt ps) ((b+4)*G.regionSize univ+3) (fairWidth b+6) T d) ∧
        (∀ T L κ d, Balance.RepairRun G (testsAt ps) ((b+4)*G.regionSize univ+3)
          (fairWidth b+6) T L κ d) ∧
        ∃ cost, G.ConstructionRun b k (fairWidth b) (G.scheduledFee b) H t cost ∧
          cost ≤ 2^57*(scheduledRate b+H+1)*b^6*(Fintype.card V + 2*Fintype.card E)) ≤
      1/2^b := by
  let _ : FairRoutine V E := computedRoutine b
  apply le_trans _ g.approximator
  apply risk_mono
  rintro t ⟨_,size,good,quality,ok,work⟩
  obtain ⟨u,run,le⟩ := g.charged H g.scheduledPrice g.projection_fit ok
  have rate : b ≤ scheduledRate b := by
    unfold scheduledRate solverRate
    dsimp only
    have h : capacityBits b ≤ capacityBits b *
        (gameRate (fairWidth b) (iterations (capacityBits b) (qualityLimit b) (inverseLimit b))+64) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have : b ≤ capacityBits b := by unfold capacityBits; omega
    omega
  have factor : 2^56*(scheduledRate b+H+b) ≤ 2^57*(scheduledRate b+H+1) := by omega
  have rows : Fintype.card (Fin (G.partitions b t).length) ≤ b+3 := by
    rw [Fintype.card_fin,partitions,levels_length,generate_length]
    omega
  refine ⟨good,quality,?_,(final_dimensions G size).boundary_run (by unfold fairWidth; omega)
    (g.room _) (numberedLayers _) (Nat.le_succ _) rows,(final_dimensions G size).kernels (by unfold fairWidth; omega)
    (g.room _),Balance.pass_program (final_dimensions G size) (by unfold fairWidth; omega)
    (g.room _),Balance.repair_program (final_dimensions G size) (by unfold fairWidth; omega)
    (g.room _),u,run,le.trans ((work _ H).trans ((construction_linear g.pos _ _ _ _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ factor))))⟩
  exact g.measured ok

end GraphAlgorithms.Congestion.Network
