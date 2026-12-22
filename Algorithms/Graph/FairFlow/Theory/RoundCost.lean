import Algorithms.Foundations.Optimization.WeightCost
import Algorithms.Graph.FairFlow.Theory.ProbeCost
import Algorithms.Matrix.Order.Theory.Cost

/-! Bound both balance games by the instruction counts of their RAM
programs. Keep the record counts for individual sparse operator clients. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {I : Type} [Fintype I] (G : Network V E) (C : I → Finset V)
open RAMLib.Weights

def netSteps (_G : Network V E) := 4*Fintype.card V + 32*Fintype.card E + 25
def gradientSteps (_G : Network V E) := 36*Fintype.card E + 25
def readoutSteps (C : I → Finset V) := 8*Fintype.card I + 32*testEntries C + 25
def priceSteps (C : I → Finset V) := 4*Fintype.card V + 32*testEntries C + 25

/-- Compute the demand error, apply the normalized tests, update the
two weights per test and blend the new flow into the running average. -/
def commitCost :=
  G.netSteps + Fintype.card V + readoutSteps C + 2*Fintype.card I + Fintype.card E

def passVisits (T : ℕ) :=
  let n := rounds (orderDepth (Fintype.card (I × Bool))) T
  2*Fintype.card I + Fintype.card E +
    n * (priceSteps C + G.gradientSteps + Fintype.card E + G.commitCost C)

theorem pass_work (T : ℕ) (d : V → ℝ) :
    let reply := fun w => Sum.inr (α := Empty) (G.downhill (G.prices C w))
    let gain := fun f => G.readout C (d-G.net f)
    let n := rounds (orderDepth (Fintype.card (I × Bool))) T
    2*Fintype.card I + Fintype.card E +
      work reply gain blend 0 (1/(4*T))
        (fun _ => priceSteps C + G.gradientSteps + Fintype.card E)
        (fun _ _ _ => G.commitCost C) n = G.passVisits C T := by
  intro reply gain n
  exact congrArg (_ + ·) (work_eq reply gain blend 0 (1/(4*T)) _ _
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => ⟨_,rfl⟩) n).1

variable {G C} {N w : ℕ}

omit [DecidableEq V] in
theorem Dimensions.depth (h : G.Dimensions C N) (room : 16*N < 2^w) :
    orderDepth (Fintype.card V) ≤ w ∧ orderDepth (Fintype.card E) ≤ w ∧
      orderDepth (Fintype.card (I × Bool)) ≤ w := by
  obtain ⟨n,m,k,_,p⟩ := h
  have wp : 0 < w := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at room; omega
  simp only [Fintype.card_prod,Fintype.card_bool]
  exact ⟨orderDepth_le wp (by omega),orderDepth_le wp (by omega),orderDepth_le wp (by omega)⟩

omit [DecidableEq V] in
theorem Dimensions.exchangeTime (h : G.Dimensions C N) (room : 16*N < 2^w) :
    Balance.exchangeTime G C + 2 ≤ (840+38*w)*N := by
  obtain ⟨dv,de,_⟩ := h.depth room
  simp only [orderDepth,Nat.log2_eq_log_two] at dv de
  obtain ⟨n,m,k,z,p⟩ := h
  have v := Nat.mul_le_mul n (show Nat.log 2 (Fintype.card V) ≤ w by omega)
  have e := Nat.mul_le_mul m (show Nat.log 2 (Fintype.card E) ≤ w by omega)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm w N]
  unfold Balance.exchangeTime Balance.testTime Balance.acceptTime Balance.rejectTime
  omega

def gameRate (w T : ℕ) := 300 + rounds w T * (840+38*w)

omit [DecidableEq V] in
private theorem Dimensions.rounds_cost (h : G.Dimensions C N) (room : 16*N < 2^w) (T : ℕ)
    {a c : ℕ} (ha : a ≤ (300+2*w)*N) (hc : c ≤ 150*N) :
    2*Fintype.card I + Fintype.card E +
      rounds (orderDepth (Fintype.card (I × Bool))) T * (a+c) ≤ gameRate w T * N := by
  have d := (h.depth room).2.2
  have k := h.rows
  have m := h.edges
  rw [gameRate,Nat.add_mul,Nat.mul_assoc]
  apply Nat.add_le_add (by omega)
  apply Nat.mul_le_mul
  · unfold rounds; gcongr
  rw [Nat.add_mul] at ha ⊢
  rw [Nat.mul_assoc] at ha ⊢
  omega

omit [DecidableEq V] in
theorem Dimensions.passVisits (h : G.Dimensions C N) (room : 16*N < 2^w) (T : ℕ) :
    G.passVisits C T ≤ gameRate w T * N := by
  apply h.rounds_cost room T <;> obtain ⟨n,m,k,z,p⟩ := h
  · unfold priceSteps gradientSteps
    rw [Nat.add_mul]
    omega
  unfold commitCost netSteps readoutSteps
  omega

omit [DecidableEq V] in
theorem Dimensions.passCost (h : G.Dimensions C N) (room : 16*N < 2^w) (T : ℕ) :
    G.passCost C T ≤ gameRate w T * N := by
  have length := (h.depth room).2.2
  have iters : Balance.steps I T ≤ rounds w T := by
    unfold Balance.steps Balance.roundCount Balance.rows rounds
    gcongr
  have turn := (Balance.turn_le h).trans
    (Nat.mul_le_mul_right N (by omega : 338 ≤ 840+38*w))
  have total := Nat.mul_le_mul iters turn
  have rows := h.rows
  have edges := h.edges
  have pos := h.pos
  rw [Network.passCost,Balance.time,Balance.initTime,gameRate,Nat.add_mul,Nat.mul_assoc]
  omega

omit [DecidableEq V] in
theorem Dimensions.probeCost (h : G.Dimensions C N) (room : 16*N < 2^w) (T : ℕ) :
    G.probeCost C T ≤ gameRate w T * N := by
  have length := (h.depth room).2.2
  have iters : Balance.steps I T ≤ rounds w T := by
    unfold Balance.steps Balance.roundCount Balance.rows rounds
    gcongr
  have total := Nat.mul_le_mul iters (h.exchangeTime room)
  obtain ⟨_,m,k,_,p⟩ := h
  rw [Network.probeCost,Balance.probeTime,Balance.prepareTime,Balance.playTime,
    Balance.initTime,gameRate,Nat.add_mul,Nat.mul_assoc]
  omega

end GraphAlgorithms.Congestion.Network
