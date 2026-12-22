import Algorithms.Matrix.Sparse.RecordColumn
import Algorithms.Machine.Algebraic.Equality

/-! Append a nonzero coordinate triple when its column is in range.
A sentinel column can discard an entry without accessing its value
in a second table. -/
noncomputable section
namespace MatrixAlgorithms.COO.Stream
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {w n i j p : ℕ} {x : ℝ} {s : D}

def liveEntry (n i j : ℕ) (x : ℝ) : Cells :=
  if j < n ∧ x ≠ 0 then entry id id (i,j,x) else []

def emitLive : Block :=
  .branch (belowLength 20 12)
    (.branch (.test .eq ![8,11]) .skip (Record.emit 4 1 [2,20,8])) .skip

theorem emitLive_spec (one : s.regs 1 = .inl 1) (zero : s.regs 11 = .inr 0)
    (len : s.regs 12 = .inl n) (row : s.regs 2 = .inl i) (col : s.regs 20 = .inl j)
    (val : s.regs 8 = .inr x) (ptr : s.regs 4 = .inl p)
    (fit : n < 2^w) (left : i < 2^w) (right : j < 2^w)
    (room : p+(liveEntry n i j x).length < 2^w) :
    ∃ t, ExecWithin w emitLive s t 9 ∧ t.regs 4 = .inl (p+(liveEntry n i j x).length) ∧
      OutputsSlice t.mem p (liveEntry n i j x) ∧ (∀ r, r ≠ 4 → t.regs r = s.regs r) ∧
      ∀ k, k < p ∨ p+(liveEntry n i j x).length ≤ k → t.mem k = s.mem k := by
  have test := wordLt_eval right fit col len
  by_cases small : j < n
  · have yes := test.trans (congrArg some (decide_eq_true small))
    have eq := eq_eval w val zero
    by_cases z : x = 0
    · simp only [liveEntry,z,ne_eq,not_true_eq_false,and_false,ite_false,List.length_nil,Nat.add_zero]
      exact ⟨s,⟨2,by decide,.branch_pos yes (.branch_pos (eq.trans (by simp [z])) .skip)⟩,
        ptr,by simp [OutputsSlice],fun _ _ => rfl,fun _ _ => rfl⟩
    rw [liveEntry,ite_eq_left ⟨small,z⟩] at room ⊢
    obtain ⟨t,go,out,data,keep,fr⟩ := Record.emit_spec (w := w) [2,20,8] ptr one
      (by decide) (by decide) room
      (show [2,20,8].map s.regs = entry id id (i,j,x) by simp [entry,row,col,val])
      (by simp [entry,Record.Valid,admissible,left,right])
    exact ⟨t,⟨9,le_rfl,.branch_pos yes (.branch_neg (eq.trans (by simp [z])) go)⟩,
      out,data.slice,keep,fr⟩
  simp only [liveEntry,small,false_and,ite_false,List.length_nil,Nat.add_zero]
  exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [small])) .skip⟩,
    ptr,by simp [OutputsSlice],fun _ _ => rfl,fun _ _ => rfl⟩

end MatrixAlgorithms.COO.Stream
