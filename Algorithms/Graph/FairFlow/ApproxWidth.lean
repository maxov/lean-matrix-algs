import Algorithms.Graph.FairFlow.OnlineCost

/-! Choose the width for the input, compiled code and the last scratch
address. A caller may reserve more storage for the local routine. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Traversal MatrixAlgorithms
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Network V E} {game : Block} {R extra : ℕ}
local notation "N" => Fintype.card V
local notation "B" => G.autoBits

def approxSpace (G : Network V E) (extra : ℕ) :=
  finishLimit G.hierarchyBase (Fintype.card V) G.autoBits + extra

def approxWidth (G : Network V E) (game : Block) (extra : ℕ) :=
  max (inputWidth G.autoBits (Fintype.card V) (Fintype.card E))
    (Nat.log2 (max (G.approxSpace extra) (withSigns (finishApprox game)).size)+1)

def Compiled (G : Network V E) (game : Block) (R extra : ℕ) :=
  let n := Fintype.card V
  let b := G.autoBits
  G.ApproxRun game R (G.approxWidth game extra) (le_max_left ..) ∧
    G.approxTime R ≤ (2^27*b^4+256*R*b^2)*(n+2*Fintype.card E+1)

theorem compile_approximator
    (mask : LocalMask G.normalized G.liveOrder B G.tableStart (directory G.tableStart B N)
      (G.approxWidth game extra) R (G.approxSpace extra) game) :
    G.Compiled game R extra := by
  have fits : max (G.approxSpace extra) (withSigns (finishApprox game)).size <
      2^G.approxWidth game extra :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  exact ⟨online_approximator (le_max_left ..) ((le_max_right ..).trans_lt fits) mask
    (Nat.le_add_right ..) ((le_max_left ..).trans_lt fits),G.approxTime_le R⟩

/-- No game is reachable when every surviving edge is a loop. -/
theorem loops_approximator (G : Network V E)
    (loops : ∀ e, G.cap e ≠ 0 → G.src e = G.dst e) : G.Compiled .skip 0 0 := by
  apply compile_approximator
  intro ps l d A u xs ys s x call
  have same (e : ↥(live G.cap)) : G.normalized.src e = G.normalized.dst e :=
    loops e ((mem_live _ _).mp e.property)
  have zero : G.normalized.weight (last id ps) x.vertices = 0 := by
    simp [weight,rootWeight,degree,same]
  exact (call.positive.ne' zero).elim

end GraphAlgorithms.Congestion.Network
