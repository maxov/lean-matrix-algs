import Applications.Cut.Uniform.Reference.Theory.Generated
import Applications.Cut.Uniform.SparseTests.Owners.Work
import Algorithms.Graph.FairFlow.ApproximatorRun
import Algorithms.Graph.FairFlow.Theory.Scale

/-! Charge the actual hierarchy deadline and packing pass to the same
polylogarithmic allowance used by the measured controller. -/
namespace UniformCut.Work
open GraphAlgorithms.Congestion SparseTests

/-- A fixed exponent absorbing the explicit constants even at n = 2. -/
def onlineExponent := 820

variable {n m q : ℕ} {H : GraphAlgorithms.Congestion.Network (Fin n) (Fin m)}

theorem hierarchy_autoBits_le (hn : 2 ≤ n) (input : H.Input (hierarchyDepth n)) :
    H.autoBits ≤ 13 * bits n := by
  have := bits_two hn
  exact input.autoBits_le.trans (by unfold hierarchyDepth; omega)

set_option exponentiation.threshold 1024 in
theorem online_budget (hn : 2 ≤ n) (input : H.Input (hierarchyDepth n)) :
    let b := H.autoBits
    let K := Network.qualityBound b (Network.confidence b b)
    let P := bits n ^ onlineExponent
    1 ≤ K ∧ 2*K ≤ (P:ℝ) ∧ b+1 ≤ P ∧
      H.approximatorTime ≤ (n+m)*bits n^817 := by
  have h := bits_two hn
  have le := hierarchy_autoBits_le hn input
  have cap : H.autoBits ≤ bits n ^ 5 := by
    rw [show 5 = 4+1 by decide,pow_succ]
    exact le.trans (Nat.mul_le_mul_right _ ((by decide : 13 ≤ 2^4).trans (Nat.pow_le_pow_left h _)))
  have enough {k : ℕ} (hk : k ≤ onlineExponent) : bits n^k ≤ bits n^onlineExponent :=
    Nat.pow_le_pow_right (by omega) hk
  obtain ⟨lo,hi⟩ := Network.quality_bound H.solver_input.pos
  refine ⟨lo,(mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans ?_,?_,?_⟩
  · suffices 2*(2^56*H.autoBits^7) ≤ bits n ^ onlineExponent by exact_mod_cast this
    calc
      _ ≤ bits n * (bits n ^ 56 * (bits n ^ 5)^7) := by gcongr
      _ = bits n ^ 92 := by rw [← pow_mul,← pow_add,← pow_succ']
      _ ≤ _ := enough (by decide)
  · have big : 1 ≤ bits n^5 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ bits n^5 * 2 := by omega
      _ ≤ bits n^5 * bits n := Nat.mul_le_mul_left _ h
      _ ≤ _ := (pow_succ (bits n) 5).symm.le.trans (enough (by decide))
  have time := H.approximator_time
  rw [Fintype.card_fin,Fintype.card_fin] at time
  apply time.trans
  calc
    _ ≤ bits n^560 * (bits n^5)^51 * ((n+m)*bits n^2) := by
      have : n+2*m+1 ≤ (n+m)*bits n^2 :=
        le_trans (by omega : n+2*m+1 ≤ (n+m)*4) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
      gcongr
    _ = (n+m)*bits n^817 := by
      rw [← pow_mul,← pow_add,mul_left_comm,← pow_add]

set_option exponentiation.threshold 1024 in
theorem packing_budget {L : Type} (hn : 2 ≤ n) (input : H.Input (hierarchyDepth n))
    (ls : List L) (owner : L → Fin n → Option (Fin q)) (len : ls.length = H.autoBits+1)
    (src dst : Fin m → Fin n) :
    let z := (entries (List.finRange m) src dst ls owner).length
    H.approximatorTime + (Owners.cost m ls.length z + 1) ≤ (n+m)*bits n^onlineExponent := by
  have h := bits_two hn
  have le := hierarchy_autoBits_le hn input
  have z := entries_bound (List.finRange m) src dst ls owner
  rw [List.length_finRange] at z
  have time := (online_budget hn input).2.2.2
  let A := (n+m)*bits n^817
  have room : (n+m)*(2048*bits n) ≤ A := by
    apply Nat.mul_le_mul_left
    calc
      _ ≤ bits n^11 * bits n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 11)
      _ ≤ _ := (pow_succ (bits n) 11).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have m1 := Nat.mul_le_mul_left m (show ls.length+1 ≤ 15*bits n by omega)
  have m2 := Nat.mul_le_mul_left m (show 1+2*ls.length ≤ 30*bits n by omega)
  have small : Owners.cost m ls.length (entries (List.finRange m) src dst ls owner).length + 1 ≤ A := by
    apply le_trans _ room
    unfold Owners.cost
    rw [mul_left_comm m 15] at m1
    rw [mul_left_comm m 30] at m2
    rw [mul_left_comm (n+m) 2048,add_mul]
    have := Nat.mul_le_mul hn h
    omega
  refine (Nat.add_le_add time small).trans ?_
  change A + A ≤ _
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left A h).trans (by
    unfold A
    rw [mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

end UniformCut.Work
