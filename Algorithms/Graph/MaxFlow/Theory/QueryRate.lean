import Algorithms.Graph.FairFlow.Theory.Bill
import Algorithms.Graph.FairFlow.Theory.BoundaryCost
import Algorithms.Graph.MaxFlow.Theory.Schedule

/-!
# Dependence of the final maximum-flow query on inverse accuracy

The Y² factor comes from the balance game. The logarithmic bit length
of Y enters twice through the precision and once through the number
of probes. No part of the hierarchy construction depends on Y.
-/
namespace GraphAlgorithms.Congestion.Network.MaxFlow

def queryRate (b Y : ℕ) := 2^147*b^16*(b+Y.log2+4)^3*Y^2

/-- The per-record budget also covers runtime accuracy selection, header
construction, copying, restoration, table conversion and constant costs. -/
theorem queryRate_bound {b Y : ℕ} (bp : 0 < b) (yp : 0 < Y) :
    let T := iterations b (2^56*b^7) Y
    (4096+4*Y.log2) + (buildRate b + solverRate (fairWidth b) T b (stages b Y)) ≤ queryRate b Y := by
  let D := b+Y.log2+4
  let X := 2^56*b^7
  let P := b^2 * D^2 * X^2 * Y^2
  have dp : 0 < D := by unfold D; omega
  have pp : 0 < P := by unfold P X; positivity
  intro T
  have t : T ≤ 180*D*X*Y := by
    have f : 4*stages b Y+6 ≤ 30*D := by unfold stages D; omega
    unfold T iterations precision
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right Y f)).trans_eq (by unfold X; ring)
  have g : gameRate (fairWidth b) T+64 ≤ 4031078764*P := by
    have w : fairWidth b ≤ 12*b := by unfold fairWidth; omega
    have bound : RAMLib.Weights.rounds (fairWidth b) T * (840+38*fairWidth b) ≤
        4031078400*P := by
      unfold RAMLib.Weights.rounds
      calc
        _ ≤ 8*(12*b)*(180*D*X*Y)^2*(1296*b) := by
          gcongr
          omega
        _ = _ := by unfold P; ring
    unfold gameRate
    omega
  calc
    _ ≤ 4096*D + (stages b Y+1+b)*(gameRate (fairWidth b) T+64) := by
      have prep : 4096+4*Y.log2+buildRate b+1400 ≤ 4096*D := by unfold buildRate boundaryRate D; omega
      rw [solverRate,Nat.add_mul (stages b Y+1),Nat.add_mul (stages b Y),one_mul,
        Nat.mul_add (stages b Y),Nat.mul_add (stages b Y)]
      omega
    _ ≤ 4096*D + 7*D*(4031078764*P) :=
      Nat.add_le_add_left (Nat.mul_le_mul (by unfold stages D; omega) g) _
    _ ≤ 2^35*D*P := by
      have : D ≤ D*P := Nat.le_mul_of_pos_right _ pp
      rw [show 7*D*(4031078764*P) = 28217551348*(D*P) by ring, Nat.mul_assoc (2^35)]
      omega
    _ = _ := by unfold queryRate P X D; ring

end GraphAlgorithms.Congestion.Network.MaxFlow
