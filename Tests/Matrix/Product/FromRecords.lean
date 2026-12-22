import Algorithms.Matrix.Sparse.DecodeRecords
import Algorithms.Matrix.Sparse.FromRecords
import Algorithms.Matrix.Sparse.EmitLive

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

-- Two distinct shipments share an address pair. Keep both and the zero.
example {s : D} (h : Decoder 8 2 s) (src : s.regs 3 = .inl 0)
    (last : s.regs 6 = .inl 9) (dst : s.regs 4 = .inl 9)
    (data : OutputsSlice s.mem 0 [.inl 8,.inl 10,.inr 3,.inl 8,.inl 10,.inr 0,
      .inl 10,.inl 10,.inr 4]) :
    ∃ t, ExecWithin (M := real) 5 decodeRecords s t 56 ∧ Decoder 8 2 t ∧
      t.regs 4 = .inl 18 ∧ OutputsSlice t.mem 9 (triples.flatMap (entry id id)) ∧
      Outside s t 9 9 :=
  decodeRecords_spec (w := 5) (xs := triples) (row := id) (col := id) h src last dst
    (by decide) (by decide) (by simp [triples]) (by simp [triples])
    (by decide) (by decide) (by decide) data

-- A sentinel column or a zero weight must leave the last word untouched.
example {s : D} {j : ℕ} {x : ℝ} (drop : j = 3 ∨ x = 0) (small : j ≤ 3)
    (one : s.regs 1 = .inl 1) (zero : s.regs 11 = .inr 0)
    (len : s.regs 12 = .inl 3) (row : s.regs 2 = .inl 0) (col : s.regs 20 = .inl j)
    (val : s.regs 8 = .inr x) (ptr : s.regs 4 = .inl 7) :
    ∃ t, ExecWithin (M := real) 3 emitLive s t 9 ∧ t.regs 4 = .inl 7 ∧ t.mem = s.mem := by
  have empty : liveEntry 3 0 j x = [] := by
    rcases drop with rfl|rfl <;> simp [liveEntry]
  obtain ⟨t,go,last,_,_,fr⟩ := emitLive_spec (w := 3) one zero len row col val ptr
    (by decide) (by decide) (by omega) (by rw [empty]; decide)
  rw [empty] at last fr
  exact ⟨t,go,last,funext fun k => fr k (by simp; omega)⟩

example : liveEntry 3 1 2 (-1) = [.inl 1,.inl 2,.inr (-1)] := by
  norm_num [liveEntry,entry]

end MatrixAlgorithms.COO.Stream
