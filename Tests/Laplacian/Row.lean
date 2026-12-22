import Algorithms.Laplacian.Factor.Storage.Rows.Scan

namespace GraphAlgorithms.Elim.Incidence.Checks
open MatrixAlgorithms Cslib.GenericRAM Machine
noncomputable section

def light : Edge 3 := ⟨1,2,1,one_pos⟩
def heavy : Edge 3 := ⟨2,1,3,by norm_num⟩
def history : Bag 3 := [light,⟨1,0,2,by norm_num⟩,⟨1,1,2,by norm_num⟩,heavy]

/-- Ignore a loop and skip one stale neighbor, retaining both directions
of a parallel edge in insertion order. All three non-loop cells are charged. -/
theorem stale {B p q r c w : ℕ} {s : D}
    (h : Reader 3 B p q r c 1 s) (rows : Rows B p history s)
    (flags : Marked (N := 3) {0} q s) (cap : 4 ≤ B) (sep : stop p 3 B ≤ r)
    (low : q+3 ≤ r) (space : r+2 ≤ c) (fit : c+2 < 2^w) :
    ∃ t, ExecWithin w readRow s t 64 ∧ Buffer 1 r c [light,heavy] t ∧
      t.regs 7 = .inr (4 : ℝ) := by
  obtain ⟨t,run,out,_⟩ := readRow_spec h rows flags (by decide) cap sep low space fit
  have b : Buffer 1 r c [light,heavy] t := out
  exact ⟨t,run,b,by simpa [light,heavy,show (1:ℝ)+3 = 4 by norm_num] using b.total⟩

end
end GraphAlgorithms.Elim.Incidence.Checks
