import Applications.Cut.Uniform.Reference.Power

/-! Charge restoration of the private solver table on each iteration.
Reusing the supply adds no random choices or failure probability. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence RAMLib RAMLib.Online RAMLib.Online.Flat Work
variable {n m k q w p pc H T : ℕ} {y : Exit 25} {b : Board n m (Fin q) (Fin k)} {σ : Active b}
    {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^w}

def firstWalk (n m k p : ℕ) := (generate n m k p).seq (.cpu (power n m k p))
def firstWalkTime (src : Online.Source) (n m : ℕ) := generateTime src n m + powerTime n m
def Walked (p w : ℕ) (y : Exit 25) (b : Board n m (Fin q) (Fin k)) (σ : Active b) := ∃ a, Powered p w y b σ a

theorem Pending.first_walk (h : Pending p w y b σ)
    (place : Placed (Source.coin w wide) prog pc (firstWalk n m k p))
    (timed : score.deadline = true) {δ : ℝ} (nn : 0 ≤ δ)
    (done : ∀ z, Walked p w z b σ → z.1 = y.1 →
      Bound (Flat.step (Source.coin w wide) prog) score
        (pc+(firstWalk n m k p).size,z.2) H T δ) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (firstWalkTime (Source.coin w wide) n m+T) (turnRisk n+δ) := by
  rw [firstWalkTime,Nat.add_assoc]
  apply h.prepare_turn place.left timed nn
  rintro z ⟨a,sample,ok⟩ key
  obtain ⟨t,run,ret,result⟩ := sample.power ok
  have free : score.pay (powerTime n m) 0 = 0 := by
    simp [Score.pay,(score.limited timed).1,(score.limited timed).2.1]
  rw [← zero_add δ,← free]
  apply Bound.cpu place.right run
  simpa only [firstWalk,Flat.Block.size,Nat.add_assoc] using! done t ⟨a,result⟩ (ret.trans key)

theorem walkTime_le (hn : 2 ≤ n) (density : m ≤ n^2) :
    Walk.time n m (tickets n) (Work.precision n onlineExponent 5) ≤
      (n+m)*bits n^94*256 := by
  let M := (n+m)*bits n^94
  have le : n+m ≤ M := Nat.le_mul_of_pos_right _ (pow_pos (bits_pos n) _)
  have tick : ticketTime n m + streamDeadline n m ≤ M*9 := by
    unfold M
    rw [Nat.mul_assoc]
    exact ticket_bound hn density
  have restore : 7*Walk.size n m (tickets n)+7 ≤ 3*ticketTime n m := by
    change 7*Walk.size n m (tickets n)+7 ≤ 3*((Words.per .bit (Walk.bits n m (tickets n))+5)*
      Walk.size n m (tickets n)+3)
    rw [add_mul]
    omega
  change 21*m+14*n+62+(7*Walk.size n m (tickets n)+7+(10*streamDeadline n m+6)) ≤ M*256
  omega

theorem powerTime_le (hn : 2 ≤ n) (density : m ≤ n^2) :
    powerTime n m ≤ (n+m)*bits n^120 := by
  let M := (n+m)*bits n^94
  have h := bits_two hn
  have le : n+m ≤ M := Nat.le_mul_of_pos_right _ (pow_pos (bits_pos n) _)
  let r := Work.precision n onlineExponent 5
  have cost : Walk.stepTime n m (tickets n) r+(17*m+9*n+26)+2 ≤ M*512 := by
    have step : Walk.time n m (tickets n) r ≤ M*256 := walkTime_le hn density
    unfold Walk.stepTime Walk.solveIntoTime
    omega
  have bound : 6*r ≤ bits n^15 := by
    rw [pow_succ]
    unfold r Work.precision onlineExponent
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((by decide : 6*2469 ≤ 2^14).trans (Nat.pow_le_pow_left h _))
  have loop : 6*r*(Walk.stepTime n m (tickets n) r+(17*m+9*n+26)+2) ≤ (n+m)*bits n^118 := by
    apply (Nat.mul_le_mul bound (cost.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left h 9)))).trans_eq
    unfold M
    ring
  have room : M ≤ (n+m)*bits n^118 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bits_pos n) (by decide))
  apply le_trans (b := (n+m)*bits n^118*bits n^2)
  · have := Nat.mul_le_mul_left ((n+m)*bits n^118) (Nat.pow_le_pow_left h 2)
    change 25*n+32+(2+(6*r*(Walk.stepTime n m (tickets n) r+(17*m+9*n+26)+2)+2)) ≤ _
    have big : (n+m)*2^94 ≤ M := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    omega
  rw [mul_assoc,← pow_add]

theorem firstWalkTime_le (wide : 2^1 < 2^w) (hn : 2 ≤ n) (density : m ≤ n^2) :
    firstWalkTime (Source.coin w wide) n m ≤ (n+m)*bits n^121 := by
  have le := (generateTime_le wide hn density).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (bits_pos n) (by decide : 107 ≤ 120)))
  apply (Nat.add_le_add le (powerTime_le hn density)).trans
  rw [← Nat.mul_two,pow_succ _ 120,← mul_assoc]
  exact Nat.mul_le_mul_left _ (bits_two hn)

end UniformCut.RAM.Numerical.Board
