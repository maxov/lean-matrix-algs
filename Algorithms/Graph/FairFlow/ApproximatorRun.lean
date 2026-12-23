import Algorithms.Graph.FairFlow.ApproximatorCost
import Algorithms.Machine.Randomness.Online.Risk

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

end GraphAlgorithms.Congestion.Network
