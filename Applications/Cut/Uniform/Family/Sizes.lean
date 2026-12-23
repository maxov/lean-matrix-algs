import Applications.Cut.Uniform.Family.PlaySize
import Algorithms.Graph.FairFlow.CompilerSize

/-! The selector has linearly many branches in the vertex bit length.
Each contains at most that many rate calls and fixed-size code. -/
noncomputable section
namespace UniformCut.RAM.Family
open GraphAlgorithms MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat
open GraphAlgorithms.Congestion.Network SparseTests Routing.Partitions Work
variable (n m b : ℕ)

theorem installAt_size (p : ℕ) : (installAt n m b p).size = (install 0 0 0).size := by
  simp only [install,installAt,finishUsing,Traversal.resumeRows,Compiler.builder_size,prepare_size,submit_size,
    Registers.size,Cslib.Program.Code.size,packRows_size,Owners.choose_size,
    Pricing.first,Pricing.weights,Pricing.weightArgs,Pricing.price_size]

theorem install_size : (install n m b).size = (install 0 0 0).size := installAt_size ..

def branchCost (t : ℕ) := (install 0 0 0).size + (t*iterationSize + fixedSize)

theorem branch_size : (branch n m b).size ≤ branchCost (bits n) := by
  simp only [branch,Flat.Block.size,install_size,Fintype.card_fin,branchCost]
  exact Nat.add_le_add_left (play_size ..) _

def signSize := (signPhase (Hierarchy.stage 0)).size
theorem size_bound :
    (program n m).size ≤ signSize + ((largest n+1)*branchCost (bits n) + 3*largest n) := by
  simp only [program,Flat.Block.size,sign_size,signSize]
  exact Nat.add_le_add_left (Flat.Block.dispatch_size (fun i _ => branch_size n m i)) _

private theorem quadratic (s a b c t : ℕ) (h : 1 ≤ t) :
    s+((13*t+1)*(a+(t*b+c))+3*(13*t)) ≤ (s+14*(a+b+c)+39)*t^2 := by
  have ht : t ≤ t^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ h
  have le := Nat.mul_le_mul (show 13*t+1 ≤ 14*t by omega)
    (show a+(t*b+c) ≤ (a+b+c)*t by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm t b]
      have := Nat.le_mul_of_pos_right a h
      have := Nat.le_mul_of_pos_right c h
      omega)
  calc
    _ ≤ s*t^2+(14*t*((a+b+c)*t)+39*t^2) := by
      have := Nat.le_mul_of_pos_right s (h.trans ht)
      omega
    _ = _ := by ring

theorem program_size : ∃ C : ℕ, ∀ n m, (program n m).size ≤ C*(bits n)^2 := by
  refine ⟨signSize+14*((install 0 0 0).size+iterationSize+fixedSize)+39,fun n m => ?_⟩
  exact (size_bound n m).trans (quadratic _ _ _ _ _ (Nat.succ_pos _))

end UniformCut.RAM.Family
