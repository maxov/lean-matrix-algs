import Algorithms.Graph.FairFlow.VerifiedApproximator
import Algorithms.Graph.FairFlow.Theory.Growth

/-! Bound the total online deadline by a polynomial in the bit
parameter times the original graph size, before compaction. -/
namespace GraphAlgorithms.Congestion.Network
open RAMLib PowerBound Traversal Regional

theorem approximator_growth {b : ℕ} (pos : 0 < b) :
    PowerBound b (approximatorRate b) 551 49 := by
  have c (x k : ℕ) (le : x ≤ 2^k) := PowerBound.const b le
  have p := PowerBound.base b
  have rounds : PowerBound b (gameRounds b (confidence b b)) 17 2 :=
    (rounds_le pos).trans (Nat.mul_le_mul_right _ (by decide : 86016 ≤ 2^17))
  have setup : PowerBound b (setupRate b) 13 1 :=
    (c 4096 12 (by decide)).add ((c 128 7 (by decide)).mul p) pos
  have propose : PowerBound b (proposalRate b) 520 47 :=
    setup.add (((c 10 4 (by decide)).mul (scheduled_growth pos)).mul
      (p.add (c 4 2 (by decide)) pos)) pos
  have forest : PowerBound b (forestRate b) 17 3 :=
    (c 54 6 (by decide)).add ((c 61664 16 (by decide)).mul (p.pow 3)) pos
  have extract : PowerBound b (extractionRate b) 29 3 :=
    (((c 672 10 (by decide)).mul forest).add (c 129 8 (by decide)) pos).add (c 214 8 (by decide)) pos
  have matchCost := ((propose.add (c 93 7 (by decide)) pos).add extract pos).add
    (c 274 9 (by decide)) pos
  have trim := (c 479 9 (by decide)).add (propose.add (c 103 7 (by decide)) pos) pos
  have split : PowerBound b (splitPrice b) 10 1 :=
    ((c 21 5 (by decide)).mul (p.add (c 7 3 (by decide)) pos)).add (c 76 7 (by decide)) pos
  have body := (split.add ((c 91 7 (by decide)).add matchCost pos) pos).add (c 76 7 (by decide)) pos
  have reply := ((rounds.mul (c 75 7 (by decide))).add (c 47 6 (by decide)) pos).add body pos
  have prune : PowerBound b (prunePrice b) 8 1 :=
    (p.mul (c 60 6 (by decide))).add (c 75 7 (by decide)) pos
  have finish := (c 91 7 (by decide)).add (((c 67 7 (by decide)).add (prune.add trim pos) pos).add
    (c 8 3 (by decide)) pos) pos
  have play := ((rounds.mul (reply.add (c 15 4 (by decide)) pos)).add
    (c 2 1 (by decide)) pos).add finish pos
  have layer := (c 20 5 (by decide)).add ((c 11 4 (by decide)).add play pos) pos
  have succ := p.add (c 1 0 (by decide)) pos
  exact (layer.add ((c 160 8 (by decide)).mul succ) pos).add
    ((c 1024 10 (by decide)).mul succ) pos

set_option exponentiation.threshold 1024 in
theorem approximator_factor {b : ℕ} (pos : 0 < b) :
    2^27*b^4+256*approximatorRate b*b^2 ≤ 2^560*b^51 :=
  (exactPower b 27 4).add (((PowerBound.const b (by decide : 256 ≤ 2^8)).mul
    (approximator_growth pos)).mul ((PowerBound.base b).pow 2)) pos

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
    (G : Network V E)
local notation "B" => G.autoBits

/-- Instruction deadline, in terms of the edge count before dropping zeros. -/
theorem approximator_time :
    G.approxTime (approximatorRate B) ≤
      2^560*B^51*(Fintype.card V+2*Fintype.card E+1) := by
  exact Nat.le_trans G.verified_approximator.2
    (Nat.mul_le_mul_right _ (approximator_factor G.solver_input.pos))

end GraphAlgorithms.Congestion.Network
