import Applications.Cut.Uniform.Solver.Advance
import Applications.Cut.Uniform.Solver.Walk.Loop
import Applications.Cut.Uniform.Solver.Walk.Start
import Applications.Cut.Uniform.Solver.Walk.Sketch

/-! Instruction counts for the rate and walk solvers are independent of
the buffer addresses, the dimensions and the requested precision. -/
noncomputable section
namespace UniformCut.RAM
open MatrixAlgorithms GraphAlgorithms.Elim.Incidence RAMLib RAMLib.Algebraic
open RAMLib.Online RAMLib.Online.Flat Grid.Coordinates
variable (n m b p : ℕ)

theorem RateLoop.advance_size (u : ℕ) : (RateLoop.advance p n m b u).size = (RateLoop.advance 0 0 0 0 0).size := by rfl

theorem Assembly.request_size (v g i r k : ℕ) : (Assembly.request n m v g p i b r k).size =
    (Assembly.request 0 0 0 0 0 0 0 0 0).size := by
  simp only [Assembly.request,Machine.Stream.storeRequest,Registers.size,Cslib.Program.Code.size]
  rfl

theorem Walk.solveInto_size (r c a q d k : ℕ) :
    (Walk.solveInto r c a q d n m k p).size = (Walk.solveInto 0 0 0 0 0 0 0 0 0).size := by
  simp only [Walk.solveInto,Walk.call,Walk.request,Solve.reuse,Machine.Stream.restore,
    Machine.Stream.resident,Machine.Stream.storeRequest,Record.Prefix.build,Record.Prefix.word,
    Record.Prefix.rational,Spill.runSlice,Spill.runAt,Registers.size,Cslib.Program.Code.size]
  rfl

theorem Walk.powerLoop_size (r c a q d k : ℕ) :
    (Walk.powerLoop r c a q d n m k p).size = (Walk.powerLoop 0 0 0 0 0 0 0 0 0).size := by
  simp only [Walk.powerLoop,Walk.advance,Walk.solveInto_size,Cslib.Program.Code.size]
  rfl

theorem Walk.start_size (g d : ℕ) : (Walk.start g d n).size = (Walk.start 0 0 0).size := by rfl

theorem Walk.sketch_size (r c a q d l g u k : ℕ) :
    (Walk.sketch r c a q d l g u n m k p).size = (Walk.sketch 0 0 0 0 0 0 0 0 0 0 0 0).size := by
  simp only [Walk.sketch,Registers.size,Walk.probeLoop,Walk.probe,Walk.solveInto_size,Tournament.privateRows,
    Spill.runAt,Cslib.Program.Code.size]
  rfl

theorem Walk.fresh_size (q : ℕ) : (Walk.fresh q n m b p).size = (Walk.fresh 0 0 0 0 0).size := by
  simp only [Walk.fresh,Decoder.batch,WordTable.generate,Decoder.resident,Decoder.program,
    Decoder.setup,Spill.runAt,Registers.size,Cslib.Program.Code.size,Flat.Block.size]
  rfl

end UniformCut.RAM
