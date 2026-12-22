import Algorithms.Foundations.Arithmetic.PowerBound
import Algorithms.Graph.FairFlow.Theory.Fee

/-! Collect the polynomial degree of the measured solver price.
The exponent includes both sorts, all refinements, the correction
schedule and preparation of the signed weights. -/
namespace GraphAlgorithms.Congestion.Network
open RAMLib PowerBound

theorem scheduled_growth {b : ℕ} (pos : 0 < b) :
    PowerBound b (scheduledRate b) 512 46 := by
  have c (x k : ℕ) (le : x ≤ 2^k) := PowerBound.const b le
  have p := PowerBound.base b
  have w : PowerBound b (fairWidth b) 5 1 :=
    ((c 2 1 (by decide)).mul p).add (c 10 4 (by decide)) pos
  have l : PowerBound b (capacityBits b) 8 1 :=
    ((c 7 3 (by decide)).mul p).add (c 66 7 (by decide)) pos
  have y : PowerBound b (inverseLimit b) 38 4 := exactPower b 38 4
  have x : PowerBound b (qualityLimit b) 130 12 := exactPower b 130 12
  have m : PowerBound b (stages (capacityBits b) (inverseLimit b)) 44 4 :=
    (c 3 2 (by decide)).mul (l.add ((c 2 1 (by decide)).mul
      ((l.add y pos).add (c 10 4 (by decide)) pos)) pos)
  have f : PowerBound b (precision (capacityBits b) (inverseLimit b)) 86 8 :=
    ((c 8 3 (by decide)).mul (m.add (c 1 0 (by decide)) pos)).mul y
  let t := iterations (capacityBits b) (qualityLimit b) (inverseLimit b)
  have count : PowerBound b t 219 20 := ((c 6 3 (by decide)).mul x).mul f
  have r : PowerBound b (Weights.rounds (fairWidth b) t) 446 41 :=
    ((c 8 3 (by decide)).mul w).mul (count.pow 2)
  have g : PowerBound b (gameRate (fairWidth b) t) 459 42 :=
    (c 300 9 (by decide)).add (r.mul ((c 840 10 (by decide)).add
      ((c 38 6 (by decide)).mul w) pos)) pos
  have solve := (((c 1400 11 (by decide)).add
    (m.mul ((c 32 5 (by decide)).add g pos)) pos).add g pos).add
      (l.mul (g.add (c 64 6 (by decide)) pos)) pos
  have build : PowerBound b (buildRate b) 10 1 :=
    ((c 15 4 (by decide)).add ((p.add (c 3 2 (by decide)) pos).mul
      (c 28 5 (by decide))) pos).add (c 236 8 (by decide)) pos
  exact (build.add solve pos).weaken pos (by decide) (by decide)

theorem scheduled_le {b : ℕ} (pos : 0 < b) : scheduledRate b ≤ 2^512*b^46 :=
  scheduled_growth pos

set_option exponentiation.threshold 1024 in
theorem scheduled_scaled {w : ℕ} (wide : 2 ≤ w) : scheduledRate (12*w) ≤ w^742 := by
  have size : PowerBound w (12*w) 4 1 :=
    (PowerBound.const w (by decide : 12 ≤ 2^4)).mul (PowerBound.base w)
  exact ((scheduled_growth (by omega : 0 < 12*w)).subst size).absorb wide

end GraphAlgorithms.Congestion.Network
