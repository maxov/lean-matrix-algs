import Algorithms.Graph.FairFlow.ApproximatorCost
import Computation.Random.Online.Risk

/-! The distribution of actual exits and their memory, for clients
that continue from the stored partition rows. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open RAMLib RAMLib.Online RAMLib.Online.Flat Cslib
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E)

def approximatorTime := G.approxTime (approximatorRate G.autoBits)

def approximatorRun : ProbComp (Trace (Exit 25)) :=
  let w := G.widthUsing G.approximatorCode G.approximatorLimit
  let src := signSource w ((inputSource G.autoBits (Fintype.card V) (Fintype.card E)).fits.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
  Online.run (step src (programUsing G.approximatorCode)) G.approximatorTime (0,start25 G.rawCells)

theorem approximator_risk :
    G.approximatorRun.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (G.ApproxOutput y)))
      ≤ 1/2^G.autoBits :=
  G.verified_approximator.1.2.2.2.2

/-- One success event for all subsequent uses of the same rows. A property
can quantify over arbitrarily many demands, including ones chosen after the run. -/
theorem approximator_returns (P : List (V → V) → Prop)
    (prove : let b := G.autoBits
      let k := qualityBound b (confidence b b)
      ∀ ps : List (V → V), ps.length = b+1 → G.Approximates ps k → k ≤ 2^56*(b:ℝ)^7 →
        G.Evaluates ps k (fairWidth b) → P ps) :
    G.approximatorRun.expectReal (fun a =>
      a.result.elim 1 (fun y => Random.miss (G.ReturnsRows y P))) ≤ 1/2^G.autoBits := by
  refine (continuation_risk G.approximator_risk (fun y => Random.miss (G.ReturnsRows y P))
    (le_refl (0:ℝ)) ?_ ?_).trans_eq (add_zero _)
  · intro y
    unfold Random.miss
    split <;> simp
  rintro y ⟨base,ps,rows,len,_,approx,quality,queries⟩
  have result : G.ReturnsRows y P := ⟨base,ps,rows,len,prove ps len approx quality queries⟩
  simp [Random.miss,result]

end GraphAlgorithms.Congestion.Network
