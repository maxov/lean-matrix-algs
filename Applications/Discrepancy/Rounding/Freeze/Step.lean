import Applications.Discrepancy.Rounding.Freeze.Guard

/-! On a hit set the limit to the current index. Otherwise
advance one position. The zero sign is reserved for exhaustion. -/
namespace MatrixDiscrepancy.Algorithm.Near
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Gaussian.Exact.RAM (Q X Prog)
open Motion (dt)
noncomputable section

variable {n d r i k w : ℕ} {x : ℚ} {l : List ℚ} {s a t : X}

def choose : Prog :=
  .branch hit (.seq (.op (.copy 2 3)) <| .seq (.op (.alu .neg 4 ![22]))
    (replaceIf (.test .lt ![5,21]) 4 22)) (.op (.alu .wordAdd 3 ![3,8]))

def loop : Prog := .loop (belowLength 3 2) (.seq inspect choose)

structure Answer (s : X) (w i : ℕ) (x : ℚ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 8 = .inl 1
  idx : s.regs 3 = .inl i
  sign : s.regs 4 = .inr x
  fit : i < 2^w

theorem found (h : Ready s k n i) (val : s.regs 5 = .inr x)
    (test : hit.eval w s = some true) (fit : i < 2^w) :
    ∃ t, Exec w choose s t 5 ∧ Exec w loop t t 2 ∧ Answer t w i (sign x) := by
  let a := (s.set 2 (.inl i)).set 4 (.inr (-(-1)))
  have neg := lt_eval (s := a) (a := 5) (b := 21) (x := x) (y := 0) w val h.nil
  obtain ⟨t,run,z,f⟩ := replaceIf_spec (s := a) (a := 4) (b := 22) (x := -(-1)) (y := -1) rfl h.neg neg
  have go : Exec w choose s t 5 :=
    .branch_pos (n := 4) test <| thenDo 3 (exec_copy h.idx fit) <|
      thenDo 2 (exec_neg (x := -1) (by exact h.neg)) run
  have ix : t.regs 3 = .inl i := (f.reg _ (by decide)).trans h.idx
  have len : t.regs 2 = .inl i := f.reg _ (by decide)
  exact ⟨_,go,.loop_exit ((belowLength_eval fit le_rfl ix len).trans (by simp)),
    (f.reg _ (by decide)).trans h.zero,(f.reg _ (by decide)).trans h.one,ix,
    by simpa [sign,← not_lt,ite_not] using z,fit⟩

theorem skip (h : Ready s k n i) (test : hit.eval w s = some false) (fit : i+1 < 2^w) :
    ∃ t, Exec w choose s t 3 ∧ Ready t k n (i+1) ∧ t.mem = s.mem := by
  exact ⟨_,.branch_neg (n := 1) test (exec_wordAdd h.idx h.one fit),
    ⟨h.zero,h.src,h.len,rfl,h.val,h.one,h.step,h.unit,h.nil,h.neg⟩,rfl⟩

end
end MatrixDiscrepancy.Algorithm.Near
