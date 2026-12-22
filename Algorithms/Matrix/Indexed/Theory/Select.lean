import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-! A witness records which positions survive a nonzero mask and fixes
their order. Repeated values remain distinct. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Select
variable {n k : ℕ} {x : Vec n} {j : Fin k → Fin n}

def keep (x : Vec n) (i : Fin n) := decide (x i ≠ 0)

def selected (x : Vec n) := (List.finRange n).filter (keep x)

theorem length_le (x : Vec n) : (selected x).length ≤ n := by
  simpa [selected] using List.length_filter_le (keep x) (List.finRange n)

def Selection (x : Vec n) (j : Fin k → Fin n) := List.ofFn j = selected x

theorem selection (x : Vec n) : Selection x (selected x).get := List.ofFn_get _

theorem Selection.length (h : Selection x j) : (selected x).length = k := by
  rw [← h, List.length_ofFn]

theorem Selection.injective (h : Selection x j) : Function.Injective j := by
  rw [← List.nodup_ofFn,h]
  exact (List.nodup_finRange n).filter _

theorem Selection.mem (h : Selection x j) (i : Fin n) : (∃ r, j r = i) ↔ x i ≠ 0 := by
  rw [← List.mem_ofFn,h]
  simp [selected,keep]

end MatrixAlgorithms.Indexed.Select
