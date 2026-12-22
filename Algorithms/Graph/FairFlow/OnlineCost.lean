import Algorithms.Graph.FairFlow.OnlineApprox

/-! Separate the cost of sampling from the per-region mask price. The
bound uses the original number of edges before zero-capacity deletion. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Traversal
variable {V E : Type} [Fintype V] [Fintype E]

local notation "N" => Fintype.card V

theorem deadline_le {b m k : ℕ} (n R : ℕ) (pos : 0 < b) (hk : k ≤ m) :
    inputTime b n m + finishCost n k b R ≤
      (2^27*b^4+256*R*b^2)*(n+2*m+1) := by
  let S := n+2*m+1
  have bp : 1 ≤ b := pos
  have hS : 1 ≤ S := by unfold S; omega
  have bn : b ≤ b*S := Nat.le_mul_of_pos_right _ hS
  have big : S ≤ b*S := Nat.le_mul_of_pos_left _ bp
  have estimate : (3*depth b+1)*(n+2*k)+1 ≤ 218*(b*S) := by
    have h := Nat.mul_le_mul (show 3*depth b+1 ≤ 217*b by unfold depth; omega)
      (show n+2*k ≤ S by unfold S; omega)
    rw [Nat.mul_assoc] at h
    omega
  have marked := Nat.mul_le_mul_left (R+86+34) estimate
  rw [show (R+86+34)*(218*(b*S)) = 218*(R*(b*S))+26160*(b*S) by ring] at marked
  have scale : b*S ≤ b^2*S := by rw [sq,Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ bp
  have sq4 : b^2*S ≤ b^4*S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right bp (by decide))
  have level : levelCost b n k (R+86)+3 ≤ 218*(R*(b*S))+27000*(b*S) := by
    have small : n ≤ S := by unfold S; omega
    unfold levelCost
    omega
  have loop := Nat.mul_le_mul_left b level
  rw [show b*(218*(R*(b*S))+27000*(b*S)) = 218*R*b^2*S+27000*(b^2*S) by ring] at loop
  have signs := (signCount_le pos n).trans (Nat.mul_le_mul_left _ (show n ≤ S by unfold S; omega))
  rw [Nat.mul_assoc] at signs
  change _ ≤ (2^27*b^4+256*R*b^2)*S
  rw [Nat.add_mul,show 2^27*b^4*S = 134217728*(b^4*S) by ring,
    show 256*R*b^2*S = 256*(R*b^2*S) by ring]
  rw [show 218*R*b^2*S = 218*(R*b^2*S) by ring] at loop
  have mn : m+n ≤ S := by unfold S; omega
  have refinement := Nat.mul_le_mul_left b (show n*24+12 ≤ 24*S by unfold S; omega)
  rw [Nat.mul_left_comm b 24] at refinement
  unfold inputTime finishCost graphCost totalCost
  omega

theorem approxTime_le (G : Network V E) (R : ℕ) :
    G.approxTime R ≤ (2^27*G.autoBits^4+256*R*G.autoBits^2)*(N+2*Fintype.card E+1) :=
  deadline_le N R G.normalized_input.pos (Fintype.card_le_of_injective _ Subtype.val_injective)

end GraphAlgorithms.Congestion.Network
