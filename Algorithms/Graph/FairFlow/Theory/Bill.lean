import Algorithms.Graph.FairFlow.Theory.RoundCost
import Algorithms.Graph.FairFlow.Theory.SolverCost

/-! Charge the complete fair solver, including validation and export,
in terms of the dimensions and the address width of the sparse inputs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Balance
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] {G : Network V E} {C : I → Finset V} (T : ℕ) {w N : ℕ}

def solverRate (w T L M : ℕ) :=
  1400 + M*(32+gameRate w T) + gameRate w T + L*(gameRate w T+64)

omit [DecidableEq V] in
theorem Dimensions.refineTime (h : G.Dimensions C N) (room : 16*N < 2^w) (M : ℕ) :
    Balance.refineTime G C T M ≤ (3+M*(32+gameRate w T))*N := by
  have n := h.vertices
  have p := h.pos
  have per : refineStepTime G C T + 1 + 2 ≤ (32+gameRate w T)*N := by
    have x := h.probeCost room T
    rw [Network.probeCost] at x
    rw [refineStepTime,changeTime,Nat.add_mul]
    omega
  have run := Nat.mul_le_mul_left M per
  rw [← Nat.mul_assoc] at run
  rw [Balance.refineTime,Nat.add_mul]
  omega

theorem Dimensions.repairCost (h : G.Dimensions C N) (room : 16*N < 2^w) (L : ℕ) :
    G.repairCost C T L ≤ (400+L*(gameRate w T+64))*N := by
  have m := h.edges
  have n := h.vertices
  have p := h.pos
  have a : G.spanning.length ≤ Fintype.card V := by simpa using G.spanning_spec.length
  have per : Balance.time G C T + Balance.extra G + 1 + 2 ≤ (gameRate w T + 64)*N := by
    have pass := h.passCost room T
    rw [Network.passCost] at pass
    rw [Balance.extra,Nat.add_mul]
    omega
  have run := Nat.mul_le_mul_left L per
  rw [← Nat.mul_assoc] at run
  rw [Network.repairCost,Balance.repairTime,Balance.setupTime,Balance.finishTime,
    Balance.walkTime,searchSteps,Fintype.card_prod,Fintype.card_bool,Nat.add_mul 400]
  omega

theorem Dimensions.fairCost (h : G.Dimensions C N) (room : 16*N < 2^w) (L M : ℕ) :
    G.fairCost C T L M ≤ solverRate w T L M*N := by
  have r := h.refineTime T room M
  have x := h.probeCost room T
  have j := h.repairCost T room L
  obtain ⟨n,m,k,z,p⟩ := h
  rw [Nat.add_mul] at r
  rw [Network.repairCost,Nat.add_mul] at j
  rw [Network.probeCost] at x
  rw [Network.fairCost,solverRate,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  unfold coreTime startTime seedTime seriesTime dischargeTime demandTime outputTime validationTime
  omega

end GraphAlgorithms.Congestion.Network
