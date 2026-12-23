import Algorithms.Graph.Congestion.Theory.Schedule
import Applications.Cut.Uniform.Reference.Theory.BottomUp

/-! Charge the hierarchy as part of the existing uniform cut setup.
An additional exponent p allows any fixed polylogarithmic oracle
price. The remaining setup includes clipping and building owner tables. -/
noncomputable section
namespace UniformCut.Work
open GraphAlgorithms.Congestion.Network

private theorem round_budget {n : ℕ} (hn : 2 ≤ n) :
    let b := hierarchyDepth n
    gameRounds b (confidence b b) + 1 ≤ bits n ^ 26 := by
  let w := bits n
  have h : 2 ≤ w := bits_two hn
  have r := rounds_le (show 0 < hierarchyDepth n by unfold hierarchyDepth; omega)
  have h2 : 1 ≤ w^2 := Nat.one_le_pow 2 _ (by omega)
  apply le_trans (Nat.add_le_add_right r 1)
  calc
    _ ≤ 2^24 * w^2 := by unfold hierarchyDepth; rw [mul_pow]; change 86016*(12^2*w^2)+1 ≤ _; omega
    _ ≤ w^24 * w^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_add]

private theorem rate_budget {n F H p : ℕ} (hn : 2 ≤ n) (price : F + H ≤ bits n^(p+32)) :
    let b := hierarchyDepth n
    rate b (confidence b b) F H ≤ bits n ^ (p+66) := by
  let b := hierarchyDepth n
  let w := bits n
  let T := gameRounds b (confidence b b)
  have h : 2 ≤ w := bits_two hn
  have hw : 0 < w := by omega
  have r : T+1 ≤ w^26 := round_budget hn
  have t : T ≤ w^26 := by omega
  have size : b+7 ≤ w^6 := by
    calc
      _ ≤ 2^5*w := by unfold b hierarchyDepth; change 12*w+7 ≤ _; omega
      _ ≤ w^5*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
      _ = _ := by rw [← pow_succ]
  have room : F+H+(forestRate b+34) ≤ w^(p+33) := by
    have enough : forestRate b+34 ≤ w^(p+32) := by
      calc
        _ ≤ 2^27*w^3 := by
          have := Nat.one_le_pow 3 w hw
          unfold forestRate b hierarchyDepth
          change 54+61664*(12*w)^3+34 ≤ _
          rw [mul_pow]
          omega
        _ ≤ w^27*w^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
        _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hw (by omega)
    apply (Nat.add_le_add price enough).trans
    rw [← mul_two,pow_succ w (p+32)]
    exact Nat.mul_le_mul_left _ h
  have oracle : (T+1)*(F*(b+7)+H+forestRate b+34*(b+7)) ≤ w^(p+65) := by
    calc
      _ ≤ (T+1)*((F+H+(forestRate b+34))*(b+7)) := by
        rw [add_mul (F+H),add_mul F,add_mul (forestRate b)]
        have := Nat.le_mul_of_pos_right H (by omega : 0 < b+7)
        have := Nat.le_mul_of_pos_right (forestRate b) (by omega : 0 < b+7)
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ w^26*(w^(p+33)*w^6) := Nat.mul_le_mul r (Nat.mul_le_mul room size)
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega
  have proj : T*T*93 ≤ w^(p+65) := by
    have f : 93 ≤ w^7 := le_trans (by decide : 93 ≤ 2^7) (Nat.pow_le_pow_left h _)
    apply (Nat.mul_le_mul (Nat.mul_le_mul t t) f).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hw (by omega)
  change (T+1)*(F*(b+7)+H+forestRate b+34*(b+7)) + T*T*93 ≤ _
  exact (Nat.add_le_add oracle proj).trans (by
    rw [← two_mul,mul_comm]
    exact (Nat.mul_le_mul_left _ h).trans (by rw [← pow_succ]))

theorem setup_budget {n m F H p other : ℕ} (hn : 2 ≤ n)
    (price : F + H ≤ bits n^(p+32)) (extra : other ≤ (n+m)*bits n^(p+95)) :
    let b := hierarchyDepth n
    other + constructionBudget b (confidence b b) F H n m ≤ (n+m)*bits n^(p+96) := by
  let b := hierarchyDepth n
  let w := bits n
  have h : 2 ≤ w := bits_two hn
  have hw : 0 < w := by omega
  have size : b * GraphAlgorithms.Congestion.Network.depth b * (n+2*m) ≤ w^17*(n+m) := by
    calc
      _ ≤ 2^15*w^2*(n+m) := by
        unfold GraphAlgorithms.Congestion.Network.depth b hierarchyDepth
        change 12*w*(72*(12*w))*(n+2*m) ≤ _
        ring_nf
        omega
      _ ≤ w^15*w^2*(n+m) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))
      _ = _ := by rw [← pow_add]
  have main : constructionBudget b (confidence b b) F H n m ≤ (n+m)*w^(p+95) := by
    apply (Nat.mul_le_mul (rate_budget hn price) size).trans
    rw [← mul_assoc,mul_comm _ (n+m),← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (by omega))
  apply (Nat.add_le_add extra main).trans
  change (n+m)*w^(p+95)+(n+m)*w^(p+95) ≤ (n+m)*w^(p+95+1)
  rw [pow_succ w (p+95),← mul_assoc,← mul_two]
  exact Nat.mul_le_mul_left _ h

end UniformCut.Work
