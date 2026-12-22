import Algorithms.Laplacian.Solve.Refinement.SparseQuery
import Algorithms.Solvers.Preconditioning.Space

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
noncomputable section
variable {w j : ℕ} {s t : D} (a : Problem) (f : Raw a.n a.n)

/-- A bound on additional cells during every prefix of the refinement
query. It is independent of the requested number of precision bits. -/
theorem query_peak (zero : s.regs 0 = .inl 0) (sys : OutputsSlice s.mem 0 (enc.encode a))
    (stored : OutputsSlice s.mem (cache a) (packed a f)) (fit : room a f w)
    (run : Exec w query s t j) :
    Clock.Local w query s j (23+(4*a.n+12+(3*a.n+(stepCost a.n a.m f.ops.length+2)+1))) := by
  obtain ⟨d,init,h,_⟩ := locate_spec a f zero sys stored fit
  obtain ⟨_,⟨_,_,work⟩,_⟩ := fromZero_spec h rfl rfl
  rw [← ((init.seq work).unique run).2]
  apply Clock.Local.seq init
  refine fromZero_peak h rfl rfl ?_ work
  intro i _
  change 17*a.n+38*a.m+24+(34*f.ops.length+20*a.n+30)+21*a.n+20+1 ≤ _
  unfold stepCost
  omega

end
end GraphAlgorithms.Refinement
