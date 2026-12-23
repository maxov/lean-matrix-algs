import Applications.Cut.Uniform.Family.BoardSize

/-! One instruction block per rate solve. The controller, power
iterations, probe batches and updates all use machine loops. -/
noncomputable section
namespace UniformCut.RAM.Family
open GraphAlgorithms MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat
open GraphAlgorithms.Elim.Incidence Numerical.Board
variable (n m b p : ℕ)

def iterationSize := (Assembly.request 0 0 0 0 0 0 0 0 0).size + (RateLoop.advance 0 0 0 0 0).size

theorem rates_size : (rates n m b p).size ≤ Work.bits n * iterationSize := by
  have rounds : RateLoop.rounds n ≤ Work.bits n := by
    simpa only [List.length_finRange] using Work.rate_calls (List.finRange n)
  apply le_trans _ (Nat.mul_le_mul_right _ rounds)
  unfold rates RateLoop.iterations
  apply Flat.Block.sequence_size
  intro j
  simp only [RateLoop.iteration,Flat.Block.size,iterationSize,RateLoop.advance_size,RateLoop.args]
  split
  · exact Nat.add_le_add_right (Nat.zero_le _) _
  rw [Registers.size,Assembly.request_size]

def fixedSize := (setCount 0 0).size +
  (((walkWeights 0 0 0 0).size + (Walk.fresh 0 0 0 0 0).size + (power 0 0 0 0).size +
    (Numerical.Board.branch 0 0 0 0).size + (resume 0 0 0 0).size + 3) + (compareMasks 0 0 0 0).size)

theorem play_size : (play n m b p).size ≤ Work.bits n * iterationSize + fixedSize := by
  have count : (setCount m b).size = (setCount 0 0).size := by rfl
  simp only [Numerical.Board.play,controller,turn,firstWalk,generate,startWalk,Flat.Block.size,decision_size,
    count,compare_size,walkWeights_size,Walk.fresh_size,power_size,resume_size,fixedSize]
  have bound := rates_size n m b p
  omega

end UniformCut.RAM.Family
