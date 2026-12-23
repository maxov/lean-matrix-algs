import Algorithms.Graph.MaxFlow.Cost
import Algorithms.Graph.MaxFlow.Theory.QueryRate

/-!
# Cost of a complete maximum-flow request

Separate building the congestion approximator from the only stage that
depends on accuracy. The last game runs on the positive edges and
(b+1)n row memberships. Scattering the output also touches every
original edge, even one whose capacity was zero.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open MatrixAlgorithms
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) {u v : V} {Y : ℕ} {ε : ℝ}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits

/-- Pay for computing the header, all of the continuation and the online
workspace allowance. The final scatter pays for m original edges. -/
theorem query_time {n b : ℕ} (np : 0 < n) (bp : 0 < b) (yp : 0 < Y) (m k : ℕ) :
    let D := LevelOrder.records n k (b+1)
    prefixTime n b Y + postTime n m k b D (lengthScale b Y) b (stages b Y) + 9 ≤
      queryRate b Y * D + 4*m := by
  intro D
  have pay := Nat.mul_le_mul_right D (queryRate_bound bp yp)
  rw [Nat.add_mul (4096+4*Y.log2),Nat.add_mul 4096] at pay
  have log := Nat.log2_le_self ((b+1)*n*2)
  have cover : (b+1)*n+k = D := rfl
  have count : n ≤ (b+1)*n := Nat.le_mul_of_pos_left _ (by omega)
  have depth : b+1 ≤ (b+1)*n := Nat.le_mul_of_pos_right _ np
  have table : ownerSize n (b+1) = (b+1)*n+n+(b+1)+1 := by unfold ownerSize; ring
  have convert : (b+1)*(n*8+12) = 8*((b+1)*n) + 12*(b+1) := by ring
  have bits : 4*Y.log2 ≤ 4*Y.log2*D := Nat.le_mul_of_pos_right _ (by omega)
  unfold prefixTime Order.orderDepth postTime stageTime conversionTime pageTime finishTime compactSize
    COO.height COO.weights COO.columns lengthScale
  rw [table,convert]
  omega

theorem clock_polylog (np : 0 < N) (yp : 0 < Y) :
    clock G Y + 9 ≤ 2^560*B^51*(N+2*M+1) +
      queryRate B Y * ((B+1)*N+A) + 4*M := by
  have charge := query_time np G.normalized_input.pos yp M A
  have setup := G.approximator_time
  unfold clock approximatorTime
  dsimp only [LevelOrder.records] at charge ⊢
  omega

variable {G}

/-- One real input selects the requested accuracy. The code and word width
are common to all terminal pairs and accuracies for each shape. -/
theorem bounded (ne : u ≠ v) (pos : 0 < ε) (hi : ε ≤ 1) :
    let y := Setup.inverse ε
    Contract G u v ε ∧
    1/ε ≤ y ∧ (y : ℝ) < 2/ε ∧
    clock G y + 9 ≤ 2^560*B^51*(N+2*M+1) +
      queryRate B y * ((B+1)*N+A) + 4*M ∧
    signCount B N ≤ 6193152*B^4*N := by
  exact ⟨verified ne pos hi,Setup.inverse_ge ε,Setup.inverse_lt pos hi,
    clock_polylog G (Fintype.card_pos_iff.mpr ⟨u⟩) (Setup.inverse_pos ε),
    signCount_le G.normalized_input.pos N⟩

end GraphAlgorithms.Congestion.Network.MaxFlow
