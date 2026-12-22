import Algorithms.Machine.Algebraic.Seek
import Algorithms.Laplacian.Sampling.Quantile.Theory.Bucket
import Algorithms.Laplacian.Sampling.Quantile.Cumulative

/-! A monotone search in the cumulative array. Register 8 is the cursor.
It can resume at the previous result during table construction. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p lo i : ℕ} {s : D} {v : Vec n} {x : ℝ}

abbrev advance := Linear.advance
abbrev seek := Linear.seek

theorem seek_spec (h : Bounds s n) (ptr : s.regs 6 = .inl p) (keys : Holds s p (cdf v))
    (target : s.regs 13 = .inr x) (left : s.regs 8 = .inl lo) (fit : p+n < 2^w)
    (le : lo ≤ i) (top : i < n) (order : ∀ j : Fin n, x < cum v (j.val+1) ↔ i ≤ j.val) :
    ∃ t, ExecWithin w seek s t (7*(i-lo)+10) ∧ t.regs 8 = .inl i ∧
      Frame {8,9,12} ∅ s t :=
  Linear.seek_spec (v := cdf v) h.one h.len ptr keys target left fit le top order

end
end GraphAlgorithms.Quantile.Machine.Bucket
