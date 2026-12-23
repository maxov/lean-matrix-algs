import Algorithms.Graph.MaxFlow.Run

/-! Isolate the cost of increasing the requested accuracy. Apart from
the logarithmic stage count, all dependence on inverse accuracy in the
deadline is a single quadratic term. No new bits are sampled in the solve. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat Cslib
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E)
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "D₀" => LevelOrder.records N A (B+1)

/-- Coefficient of the quadratic term, with s refinements of the cut.
The three powers of s come from the number of probes and their precision. -/
def roundRate (b s : ℕ) :=
  let w := fairWidth b
  (s+1+b) * (8*w*(6*(2^56*b^7)*(4*s+6))^2 * (840+38*w))

theorem solver_rate (b Y : ℕ) :
    let s := stages b Y
    solverRate (fairWidth b) (lengthScale b Y) b s =
      1700+332*s+364*b + roundRate b s * Y^2 := by
  dsimp only [solverRate,gameRate,Weights.rounds,lengthScale,iterations,precision,roundRate]
  ring

def overhead (n m k b s : ℕ) :=
  prefixTime + stageTime n k (b+1) + pageTime n k (b+1) + 138 + (32+19*k+4*m) +
    (buildRate b + 1700+332*s+364*b) * LevelOrder.records n k (b+1)

omit [DecidableEq V] [DecidableEq E] in
theorem clock_eq (Y : ℕ) :
    clock G Y = G.approximatorTime + overhead N M A B (stages B Y) +
      roundRate B (stages B Y) * D₀ * Y^2 := by
  rw [clock,postTime,finishTime,solver_rate]
  unfold overhead
  ring

/-- Full deadline through halt. The first term covers sampling and
construction. The last term scales as Y² times a cubic in log₂ Y. -/
theorem clock_bound (Y : ℕ) :
    clock G Y ≤ 2^560*B^51*(N+2*M+1) + overhead N M A B (stages B Y) +
      roundRate B (stages B Y) * D₀ * Y^2 := by
  rw [clock_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right G.approximator_time _) _

variable {G} {u v : V} {ε : ℝ}

/-- With inverse accuracy rounded up, the only input restrictions are
distinct terminals and the requested accuracy in (0,1]. -/
theorem approximate (ne : u ≠ v) (pos : 0 < ε) (hi : ε ≤ 1) :
    Contract G u v ⌈1/ε⌉₊ ε :=
  verified ne (Nat.ceil_pos.mpr (by positivity)) pos hi (Nat.le_ceil _)

/-- A client can ask for a consequence of the cut and flow guarantees
on the actual output cells, without modifying the instruction deadline. -/
theorem meets (ne : u ≠ v) (pos : 0 < ε) (hi : ε ≤ 1) (P : Exit 88 → Prop)
    (prove : ∀ y, Result G u v ε y → P y) :
    (execution G u v ⌈1/ε⌉₊ ε).expectReal
      (fun a => a.result.elim 1 (fun y => Random.miss (P y))) ≤ 1/2^B := by
  have first := (approximate (G := G) ne pos hi).2.2.2.2
  refine (continuation_risk first (fun y => Random.miss (P y)) (le_refl (0:ℝ))
    ?_ ?_).trans_eq (add_zero _)
  · intro y
    unfold Random.miss
    split <;> simp
  intro y ok
  simp [Random.miss,prove y ok]

end GraphAlgorithms.Congestion.Network.MaxFlow
