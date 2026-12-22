import Algorithms.Matrix.Sparse.FromRecords

/-! Preserve the order of equal coordinates and keep explicit zeros.
An empty stream still produces the three array headers. -/
noncomputable section
namespace MatrixAlgorithms.COO.Stream
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

private def triples : List (ℕ × ℕ × ℝ) := [(0,1,3),(0,1,0),(1,1,4)]

example {s : D} (h : Bounds s 3) (src : s.regs 3 = .inl 12) (dst : s.regs 4 = .inl 0)
    (data : OutputsSlice s.mem 12 (triples.flatMap (entry id id))) :
    ∃ t, ExecWithin (M := real) 5 fromRecords s t 84 ∧
      OutputsSlice t.mem 0 [.inl 3,.inl 0,.inl 0,.inl 1,.inl 3,.inl 1,.inl 1,.inl 1,
        .inl 3,.inr 3,.inr 0,.inr 4] ∧ t.regs 4 = .inl 12 ∧ Outside s t 0 12 := by
  have spec := fromRecords_spec (w := 5) (xs := triples) (row := id) (col := id) h src dst
    (by simp [triples]) (by simp [triples]) (by decide) (by decide) (by decide) data
  rw [numbered_cells] at spec
  exact spec

example {s : D} (h : Bounds s 0) (src : s.regs 3 = .inl 2) (dst : s.regs 4 = .inl 2) :
    ∃ t, ExecWithin (M := real) 3 fromRecords s t 21 ∧
      OutputsSlice t.mem 2 [.inl 0,.inl 0,.inl 0] ∧ t.regs 4 = .inl 5 ∧ Outside s t 2 3 := by
  have spec := fromRecords_spec (w := 3) (xs := []) (row := @id ℕ) (col := @id ℕ) h src dst
    (by simp) (by simp) (by decide) (by decide) (by decide) (by simp [OutputsSlice])
  rw [numbered_cells] at spec
  exact spec

end MatrixAlgorithms.COO.Stream
