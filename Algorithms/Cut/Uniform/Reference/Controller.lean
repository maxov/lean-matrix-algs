import Algorithms.Cut.Uniform.Reference.Resume
import Algorithms.Machine.Randomness.Online.AdaptiveLoop

/-! A single adaptive loop for the numerical game. Each successful
turn reinstates the invariant with one fewer step in the proof. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open RAMLib RAMLib.Algebraic RAMLib.Online RAMLib.Online.Flat
variable {n m k q w p N pc H T : ℕ} {b : Board n m (Fin q) (Fin k)}
    {s : Data 25} {a : CurrentState b} {prog : Program 25} {score : Score (Exit 25)}
    {wide : 2^1 < 2^w}

def controller (n m k p : ℕ) : Flat.Block 25 :=
  .loop (belowLength 0 8) (.seq (turn n m k p) (.cpu (resume n m k p)))

def iterationTime (src : Online.Source) (n m k : ℕ) :=
  turnTime src n m k + (repriceTime n m k+4)

theorem Playing.run (h : Playing p w b N a s) (param : (parameter k : ℝ) = b.K)
    (place : Placed (Source.coin w wide) prog pc (controller n m k p))
    (timed : score.deadline = true) {δ : ℝ} (nn : 0 ≤ δ)
    (done : ∀ a z, Position p w z b a → Approximation b.G (b.winner a).val.toFinset →
      Bound (Flat.step (Source.coin w wide) prog) score (pc+(controller n m k p).size,z) H T δ) :
    Bound (Flat.step (Source.coin w wide) prog) score (pc,s) H
      (N*(iterationTime (Source.coin w wide) n m k+2)+2+T) (N*turnRisk n+δ) := by
  have risk : 0 ≤ turnRisk n := by unfold turnRisk Work.share; positivity
  refine Bound.adaptiveLoop place timed risk nn (Playing p w b)
    (fun a => decide (0 < a.labels.length)) h ?_ ?_ ?_ ?_
  · exact fun i a z hz => wordLt_eval (Nat.two_pow_pos w) hz.fit hz.zero hz.idx
  · intro a z hz
    simp [hz.safe.stopped]
  · intro i a z hz live U d hd cont
    have ne : a.labels ≠ [] := List.length_pos_iff.mp (of_decide_eq_true live)
    have pending := hz.prepared ne
    rw [iterationTime,Nat.add_assoc]
    apply pending.turn param place.body.left timed hd
    intro y advanced key
    obtain ⟨a',t,go,ok⟩ := advanced.resume hz.safe pending.wide (key.trans hz.idx) hz.fit
    have free : score.pay (repriceTime n m k+4) 0 = 0 := by simp [Score.pay,(score.limited timed).1]
    rw [← zero_add d,← free]
    apply Bound.cpu place.body.right go
    simpa only [Flat.Block.size,Nat.add_assoc] using cont a' t ok
  intro i a z hz stop
  have no : a.labels = [] := by simpa using stop
  exact done a z hz.held (hz.safe.accurate no)

end UniformCut.RAM.Numerical.Board
