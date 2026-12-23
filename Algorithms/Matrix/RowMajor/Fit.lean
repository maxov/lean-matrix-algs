import Algorithms.Matrix.RowMajor.Layout

/-! Width checks for a supplied row-major table. A zero product need
not bound either dimension, so each dimension is checked separately. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

theorem table_fits {m n w : ℕ} (A : Mat m n) (hm : m < 2^w) (hn : n < 2^w)
    (room : 3+m*n ≤ 2^w) : InputFits w (tableEnc.encode ⟨m,n,A⟩) := by
  obtain ⟨_,_,_,_,_,valid⟩ := table_result (a := ⟨m,n,A⟩) (ret := 0)
    (s := initial (tableEnc.encode ⟨m,n,A⟩)) (p := 0) rfl (by simpa using room)
    hm hn (table_slice.mp (initial_slice _))
  exact ⟨by rw [table_length]; exact room,valid⟩

end MatrixAlgorithms.Dense
