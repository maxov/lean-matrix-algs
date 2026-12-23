import Applications.Cut.Uniform.Reference.Countdown
import Applications.Cut.Uniform.Reference.Controller
import Applications.Cut.Uniform.Reference.Decide

/-! From the first assembled request to a mask under the original
capacities. The probability bound includes every adaptive call. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat Work GraphAlgorithms
variable {n m k q w p pc H T : ℕ} {b : Board n m (Fin q) (Fin k)}
    {y : Exit 25} {prog : Program 25} {score : Score (Exit 25)} {wide : 2^1 < 2^w}

def play (n m k p : ℕ) : Flat.Block 25 :=
  .seq (.cpu (setCount m k)) (.seq (controller n m k p) (.cpu (compareMasks n m k p)))

def playTime (src : Online.Source) (n m k : ℕ) :=
  countTime n + (5*(bits n^onlineExponent)^3*(iterationTime src n m k+2)+2+compareTime n m)

def Solution (G : GraphAlgorithms.Graph n m) (w : ℕ) (y : Exit 25) :=
  ∃ (j : ℕ) (S : Finset (Fin n)), y.1 = .inl j ∧ y.1 = y.2.regs 8 ∧ j+n ≤ 2^w ∧
    (∀ i, y.2.mem (j+i.val) = .inr (Cut.indicator S i)) ∧ Approximation G S

theorem Loaded.play (h : Loaded p w y b) (cond : b.Conditions onlineExponent)
    (param : (parameter k : ℝ) = b.K)
    (place : Placed (Source.coin w wide) prog pc (Board.play n m k p))
    (timed : score.deadline = true) {δ : ℝ} (nn : 0 ≤ δ)
    (done : ∀ z, Solution b.G w z →
      Bound (Flat.step (Source.coin w wide) prog) score (pc+(Board.play n m k p).size,z.2) H T δ) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,y.2) H
      (playTime (Source.coin w wide) n m k+T) (3*((n:ℝ)^5)⁻¹+δ) := by
  obtain ⟨s,start,ready⟩ := h.countdown cond param
  have free (j : ℕ) : score.pay j 0 = 0 := by simp [Score.pay,(score.limited timed).1]
  have run := ready.run (H := H) (T := compareTime n m+T) param place.right.left timed nn (by
    intro a z pos ok
    obtain ⟨t,cmp,j,key,fit,data⟩ := pos.compare
    have last := done (t.regs 8,t) ⟨j,_,key,rfl,fit,data,ok⟩
    rw [← zero_add δ,← free (compareTime n m)]
    apply Bound.cpu place.right.right cmp
    simpa only [Board.play,Flat.Block.size,Nat.add_assoc] using last)
  have cpu := Bound.cpu place.left start run
  rw [free,zero_add] at cpu
  have cap : b.turns ≤ 5*(bits n^onlineExponent)^3 := cond.cap
  have risk : (b.turns:ℝ)*turnRisk n ≤ 3*((n:ℝ)^5)⁻¹ :=
    Numerical.budget b.hn (by decide : 1 ≤ onlineExponent) cap 5
  apply cpu.mono le_rfl _ (add_le_add risk le_rfl)
  unfold playTime
  have le := Nat.mul_le_mul_right (iterationTime (Source.coin w wide) n m k+2) cap
  omega

end UniformCut.RAM.Numerical.Board
