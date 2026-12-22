import Algorithms.Discrepancy.Rounding.Halving.Data

import Algorithms.Machine.Algebraic.Array
import Algorithms.Machine.Algebraic.Arithmetic

/-! Read the candidate, advance by two cells, count it and select
the unit or quadratic threshold. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

structure Base (s : X) (B k : ℕ) (v : ℚ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  index : s.regs 2 = .inl k
  unit : s.regs 7 = .inr 1
  pot : s.regs 8 = .inr v
  scale : s.regs 9 = .inr (decrease B k)
  four : s.regs 10 = .inr 4

structure Lane (s : X) (B k : ℕ) (v : ℚ) (n p j m : ℕ) : Prop extends Base s B k v where
  levels : s.regs 3 = .inl n
  ptr : s.regs 4 = .inl p
  todo : s.regs 5 = .inl m
  tried : s.regs 6 = .inl j

def check : Prog :=
  .seq (.op (.load 13 4)) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.load 11 4)) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.alu .sub 11 ![8,11])) <|
  .seq (.op (.alu .mul 12 ![9,7])) (replaceIf (belowLength 0 13) 12 7)

def reject : Cond Q 16 := .test .lt ![11,12]

theorem check_spec (h : Lane s B k v n p j m) (tag : s.mem p = .inl b.toNat)
    (val : s.mem (p+1) = .inr x) (fit : p+2 < 2^w) (next : j+1 < 2^w) :
    ∃ t, Exec w check s t 9 ∧ Lane t B k v n (p+2) (j+1) m ∧
      reject.eval w t = some (!(passes B k v (b,x))) ∧ t.mem = s.mem := by
  let a := ((((((s.set 13 (.inl b.toNat)).set 4 (.inl (p+1))).set 11 (.inr x)).set 4
    (.inl (p+2))).set 6 (.inl (j+1))).set 11 (.inr (v-x))).set 12 (.inr (decrease B k*1))
  have flag := (Bool.toNat_le b).trans_lt (by omega : 1 < 2^w)
  have test := wordLt_eval (s := a) (idx := 0) (len := 13) (Nat.two_pow_pos w) flag h.zero rfl
  obtain ⟨t,part,out,f⟩ := replaceIf_spec (s := a) (x := decrease B k*1) (y := 1)
    (a := 12) (b := 7) rfl h.unit test
  have go : Exec w check s t 9 :=
    thenDo 8 (exec_read h.ptr tag (by omega) (decide_eq_true flag)) <|
    thenDo 7 (exec_wordAdd (u := p) (v := 1) (by exact h.ptr) (by exact h.one) (by omega)) <|
    thenDo 6 (exec_read (a := p+1) rfl (by exact val) (by omega) rfl) <|
    thenDo 5 (exec_wordAdd (u := p+1) (v := 1) rfl (by exact h.one) fit) <|
    thenDo 4 (exec_wordAdd (u := j) (v := 1) (by exact h.tried) (by exact h.one) next) <|
    thenDo 3 (exec_sub (x := v) (y := x) (by exact h.pot) rfl) <|
    thenDo 2 (exec_mul (x := decrease B k) (y := 1) (by exact h.scale) (by exact h.unit)) part
  have saved := Frame.scratch go.within {4,6,11,12,13} (by decide)
  have cmp := lt_eval (a := 11) (x := v-x) w (f.reg _ (by decide)) out
  refine ⟨_,go,⟨⟨(saved.reg _ (by decide)).trans h.zero,(saved.reg _ (by decide)).trans h.one,
    (saved.reg _ (by decide)).trans h.index,(saved.reg _ (by decide)).trans h.unit,
    (saved.reg _ (by decide)).trans h.pot,(saved.reg _ (by decide)).trans h.scale,
    (saved.reg _ (by decide)).trans h.four⟩,(saved.reg _ (by decide)).trans h.levels,
    f.reg _ (by decide),(saved.reg _ (by decide)).trans h.todo,f.reg _ (by decide)⟩,
    cmp.trans ?_,saved.mem_eq⟩
  cases b <;> simp [passes,← decide_not]

end
end MatrixDiscrepancy.StepCount.Halving
