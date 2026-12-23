import Foundations.Approximation.Root
import Computation.Algebraic.Formula.Operations
import Computation.Algebraic.Scan
import Computation.Memory.Scratch

/-! Dyadic square root as a unary subroutine. All inputs execute
the same fixed number of steps, even outside the certified interval. -/
noncomputable section
namespace RAMLib.Approximation.Root
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {n w i : ℕ} {x : ℝ} {s : Data real 10}

def init : Code real 10 :=
  .seq (.op (.const 2 (.word 0))) <|
  .seq (.op (.const 3 (.word 1))) <|
  .seq (.op (.const 4 (.rational 0))) <|
  .seq (.op (.const 5 (.rational (1/2)))) (.op (.const 6 (.rational (1/2))))

def bisect : Code real 10 :=
  .seq (.op (.alu .add 7 ![4,5])) <|
  .seq (.op (.alu .mul 8 ![7,7])) <|
  .seq (.op (.alu .mul 5 ![5,6])) <|
  selectField (.test .lt ![0,8]) 4 4 7

structure Approx (x : ℝ) (i : ℕ) (s : Data real 10) : Prop where
  arg : s.regs 0 = .inr x
  cur : s.regs 4 = .inr (lower x i)
  delta : s.regs 5 = .inr (half i)
  ratio : s.regs 6 = .inr (1/2)

theorem bisect_spec (p : Approx x i s) (w : ℕ) :
    ∃ t, Exec w bisect s t 6 ∧ Approx x (i+1) t ∧ Frame {4,5,7,8} ∅ s t := by
  let a := lower x i + half i
  let u := ((s.set 7 (.inr a)).set 8 (.inr (a*a))).set 5 (.inr (half i*(1/2)))
  have cmp := lt_eval (s := u) (K := ℝ) (a := 0) (b := 8) (x := x) (y := a*a) w
    (by exact p.arg) rfl
  obtain ⟨t,h,val,f⟩ := selectField_spec (j := 4) (k := 7) (x := lower x i) (y := a)
    4 cmp (by exact p.cur) rfl
  have run : Exec w bisect s t 6 := thenDo 5 (exec_add p.cur p.delta) <|
    thenDo 4 (exec_mul (x := a) (y := a) rfl rfl) <|
    thenDo 3 (exec_mul (x := half i) (y := (1/2:ℝ)) (by exact p.delta) (by exact p.ratio)) <|
    h
  refine ⟨_,run,⟨(f.reg 0 (by decide)).trans p.arg,val,?_,(f.reg 6 (by decide)).trans p.ratio⟩,
    Frame.scratch run.within _ (by decide)⟩
  rw [f.reg 5 (by decide),half,pow_succ]
  rfl

def step : Code real 10 :=
  .seq bisect (.op (.alu .wordAdd 2 ![2,3]))

structure Inv (n : ℕ) (x : ℝ) (i : ℕ) (s : Data real 10) : Prop extends Approx x i s where
  len : s.regs 1 = .inl n
  idx : s.regs 2 = .inl i
  one : s.regs 3 = .inl 1

theorem step_spec (p : Inv n x i s) (fit : i+1 < 2^w) :
    ∃ t, Exec w step s t 7 ∧ Inv n x (i+1) t := by
  obtain ⟨t,run,a,fr⟩ := bisect_spec p.toApprox w
  have one := (fr.reg 3 (by decide)).trans p.one
  have tick := exec_wordAdd (dst := 2) ((fr.reg 2 (by decide)).trans p.idx) one fit
  exact ⟨_,run.seq tick,⟨⟨a.arg,a.cur,a.delta,a.ratio⟩,(fr.reg _ (by decide)).trans p.len,rfl,one⟩⟩

def unary : Formula.Unary where
  eval n x := lower x n
  cost n := 5+(n*(7+2)+2)+1
  code := .seq (.seq init (.loop (belowLength 2 1) step)) (.op (.copy 0 4))
  spec := by
    intro w n x s arg len wide fit
    have start : ∃ t, Exec w init s t 5 ∧ Inv n x 0 t := by
      refine ⟨_,thenDo 4 (exec_word (Nat.two_pow_pos w)) <| thenDo 3 (exec_word wide) <|
        thenDo 2 exec_zero <| thenDo 1 (exec_rational w (1/2)) (exec_rational w (1/2)),
        ⟨⟨arg,rfl,?_,?_⟩,len,rfl,rfl⟩⟩
      all_goals norm_num [Data.set,half]
    obtain ⟨u,h,a⟩ := start
    obtain ⟨t,e,b⟩ := scanExact 2 1 fit (Inv n x) (fun _ _ g => ⟨g.idx,g.len⟩) a
      (fun _ _ g lt => step_spec g (Nat.lt_of_le_of_lt lt fit))
    exact ⟨_,(h.seq e).seq (exec_realCopy b.cur),rfl,b.len,
      (Frame.scratch (h.seq e).within Set.univ rfl).mem_eq⟩

end RAMLib.Approximation.Root
