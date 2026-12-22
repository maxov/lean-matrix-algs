import Algorithms.Matrix.Sparse.MulVec.Correctness

/-! Work uses the row and stored entry counts. Width also accounts for the vector. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {s : D} {w z : ℕ}

/-- Linear in rows and stored entries, including when n dominates both. -/
theorem mulVec_work : UniformComputableInO enc vectorEnc result (fun a => a.m+a.z) (· + 1)
    (fun a w => Cslib.WordRAM.logWidth 8 (extent a) ≤ w) :=
  mulVec_time.workAt (c := 25) (by decide) (by decide) (fun a _ => init a) (fun _ => by omega)

/-- For clients that need one size function for both work and width. -/
theorem mulVec_work_extent : RealComputableInO result (· + 1) extent := by
  apply mulVec_time.work (k := 8) (c := 25) (by decide) (by decide) (by decide)
  · exact fun a _ => init a
  · intro a; unfold extent size width height weights columns; omega

@[deprecated mulVec_time (since := "2026-12-21")]
alias mv_time := mulVec_time

@[deprecated mulVec_run (since := "2026-12-21")]
alias mv_run := mulVec_run

@[deprecated mulVec_work_extent (since := "2026-12-21")]
alias mv_work := mulVec_work_extent

@[deprecated mulVec_work (since := "2026-12-21")]
alias mv_sparse := mulVec_work

end
end MatrixAlgorithms.COO
