import Algorithms.Laplacian.Sparsification.Input
import Computation.Random.Online.Space

/-! End-to-end fair-bit execution for the program family. The time limit
covers the graph setup, all sources, factor, solves, sampling and halt.
A timeout, a fault or an incorrect graph contributes one to the same loss. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated Resistance
variable {n m K Y w r : ℕ} {G : Graph n m} {ε W : ℝ}

def Answer (G : Graph n m) (k w : ℕ) (ε : ℝ) (x : Exit r) :=
  ∃ (p : ℕ) (B : Graph n k), x.1 = .inl p ∧ p < 2^w ∧ p + COO.width k ≤ 2^w ∧
    Cslib.GenericRAM.OutputsSlice x.2.mem p (Edges.graphEnc.encode ⟨n,k,B⟩) ∧ Sampled G B ∧
    G.Sparsifies B k ε

namespace Dimensions
variable (d : Dimensions)

def body : Flat.Block 32 :=
  .seq (.cpu (schedule d.m d.count)) <|
  .seq (onlineScores d.arena d.n d.m d.count d.K 2)
    (finalStage d.scores d.m d.requested d.K)

theorem uniform : Parameters.Uniform bank body :=
  .seq (.cpu schedule_template)
    (.seq (onlineScores_uniform arena_word args.1 args.2.1 count_word args.2.2.1 (.const 2))
      final_uniform)

def fuel (W : ℝ) :=
  9 + (onlineScoresCost d.n d.m d.count d.K 2 W (1/2) + (stageTime d.m d.requested d.K+1))

structure Space (w : ℕ) (W : ℝ) : Prop where
  code : d.body.size < 2^w
  confidence : d.K < 2^w
  accuracy : d.Y < 2^w
  budget : ∃ u, Allocation d.n d.m d.count d.K 2 d.arena u w
  roots : prepareBits W (1/2) + 1 < 2^w
  radix : 2^drawBits d.m d.requested d.K < 2^w
  room : bound d.scores d.m d.requested < 2^w

theorem Space.small {d : Dimensions} (space : d.Space w W) :
    2^1 < 2^w ∧ d.n < 2^w ∧ COO.width d.m + 2 < 2^w ∧ d.arena < 2^w := by
  obtain ⟨u,allocation⟩ := space.budget
  have limit := allocation.large
  have gap := allocation.gap
  unfold batchEnd batchBase tapeBase at gap
  have := Nat.two_pow_pos u
  omega

theorem reference (G : Graph d.n d.m) (space : d.Space w W) (h : G.PositiveConnected)
    (hn : 1 < d.n) (hk : 0 < d.K) (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ d.Y)
    (ratio : ∀ e, G.weight e ≤ W * G.unitWeight) (two : 2^1 < 2^w) :
    (Trial.check d.body 21 (Answer G d.requested w ε) 0).risk (Source.coin w two) (d.fuel W)
      (0,initialState 32 (request G d.K d.Y)) ≤ 7/d.K := by
  let S := Source.coin w two
  let J := Trial.check d.body 21 (Answer G d.requested w ε) 0
  have placed : Placed S J.code 0 d.body := Placed.top _ _ space.code
  obtain ⟨u,allocation⟩ := space.budget
  obtain ⟨_,fit,cap,arenaFit⟩ := space.small
  obtain ⟨y,init,data⟩ := schedule_spec G d.K d.Y cap allocation.rows
  have solve := onlineScores_spec (H := d.fuel W) (T := stageTime d.m d.requested d.K+1)
    (test := J.score) allocation (by norm_num : (0:ℝ) < 1/2) ratio space.roots arenaFit
    placed.right.left data rfl
    (fun z σ => finiteDraws G (table G z 2 (1/2) σ) d.requested d.K ε) (by
      intro z σ s src
      have gap : COO.width d.m < batchEnd d.n d.m d.count := by
        unfold batchEnd batchBase tapeBase
        omega
      refine finalStage_spec (ε := ε) placed.right.right src rfl gap fit space.radix space.room ?_
      intro t B sampled good out _
      obtain ⟨p,addr,valid,room,cells,_⟩ := out
      rw [graph_length] at room
      have move : real.validMove S.width (t.regs 21) = true := by
        rw [addr]
        exact decide_eq_true valid
      have result : Answer G d.requested w ε (t.regs 21,t) := ⟨p,B,addr,valid,room,cells,sampled,good⟩
      have stop := Trial.success (s := S) (a := d.body) (out := 21) (x := t)
        (P := Answer G d.requested w ε) (H := d.fuel W) space.code move result (le_refl _)
      simpa only [body,Flat.Block.size,Nat.add_assoc,zero_add] using! stop)
  have run := (Bound.cpu placed.left init.within solve).deadline rfl
  exact (run.le (d.fuel W) le_rfl (fun _ => le_rfl)).trans (sparsify_bits h hn hk he small inv)

end Dimensions
end GraphAlgorithms.Graph.Sparsification.Machine
