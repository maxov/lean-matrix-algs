import Applications.Cut.Uniform.Family.Code
import Applications.Cut.Uniform.Solver.Size
import Applications.Cut.Uniform.SparseTests.Size

/-! Fixed-size instructions shared by all branches of the scale selector. -/

noncomputable section
namespace UniformCut.RAM.Family
open GraphAlgorithms MatrixAlgorithms RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat
open GraphAlgorithms.Congestion.Network Numerical.Board
variable (n m b p : ℕ)

open SparseTests

theorem sign_size : (signPhase (Hierarchy.stage p)).size = (signPhase (Hierarchy.stage 0)).size := by rfl

theorem prepare_size : (prepare n m b p).size = (prepare 0 0 0 0).size := by rfl

theorem submit_size : (submit n m b p).size = (submit 0 0 0 0).size := by
  simp only [submit,Assembly.start,Assembly.request_size,Registers.size,Cslib.Program.Code.size]
  rfl

theorem evaluate_size (r c : ℕ) : (evaluate n m b p r c).size = (evaluate 0 0 0 0 0 0).size := by rfl

theorem resume_size : (resume n m b p).size = (resume 0 0 0 0).size := by
  simp only [resume,reprice,Cslib.Program.Code.size,prepare_size,submit_size,evaluate_size,
    Registers.size,Pricing.price_size]

theorem update_size : (Numerical.Board.update n m b p).size = (Numerical.Board.update 0 0 0 0).size := by
  simp only [Numerical.Board.update,Registers.size,Pricing.update_size]

theorem sweep_size : (Numerical.Board.sweep n m b p).size = (Numerical.Board.sweep 0 0 0 0).size := by
  simp only [Numerical.Board.sweep,Registers.size,Sweep.resident_size]

theorem power_size : (power n m b p).size = (power 0 0 0 0).size := by
  simp only [power,Walk.start_size,Walk.powerLoop_size,Cslib.Program.Code.size]

theorem sketch_size : (sketch n m b p).size = (sketch 0 0 0 0).size := by
  simp only [sketch,Walk.sketch_size]

theorem compare_size : (compareMasks n m b p).size = (compareMasks 0 0 0 0).size := by
  simp only [compareMasks,evaluate_size,Cslib.Program.Code.size]

theorem decision_size : (Numerical.Board.branch n m b p).size = (Numerical.Board.branch 0 0 0 0).size := by
  simp only [Numerical.Board.branch,fast,sketch_size,sweep_size,update_size,Cslib.Program.Code.size]

theorem walkWeights_size : (walkWeights n m b p).size = (walkWeights 0 0 0 0).size := by rfl

end UniformCut.RAM.Family
