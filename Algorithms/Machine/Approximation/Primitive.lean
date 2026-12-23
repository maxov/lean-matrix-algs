import Algorithms.Machine.Memory.Scratch
import Algorithms.Foundations.Approximation.Primitive
import Algorithms.Machine.Algebraic.Scan
import Algorithms.Machine.Algebraic.Arithmetic

/-! Evaluate the integrated geometric or exponential series at x.
Register 0 contains x, register 1 the term count and register 7 the
coefficient ratio. The accumulator is returned in register 8. -/
noncomputable section
namespace RAMLib.Approximation.Series
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {n i w : ℕ} {s : Data real 10} {a x : ℝ}

def coefficient (fact : Bool) (a : ℝ) (i : ℕ) :=
  if fact then a^i / i.factorial else a^i

def term (fact : Bool) (a x : ℝ) (i : ℕ) := coefficient fact a i * x^(2*i+1)

theorem update (fact : Bool) (a x : ℝ) (i : ℕ) :
    term fact a x i * (a*x*x) / (if fact then (↑(i+1:ℕ):ℝ) else 1) = term fact a x (i+1) := by
  cases fact <;> simp [term,coefficient,Nat.factorial_succ,pow_succ,mul_add,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem add_term (fact : Bool) (a x : ℝ) (i : ℕ) :
    primitive (coefficient fact a) i x + term fact a x i / ((2*i:ℕ)+1:ℝ) =
      primitive (coefficient fact a) (i+1) x := by
  rw [primitive,primitive,Finset.sum_range_succ,term,mul_div_assoc]

structure Inv (fact : Bool) (a x : ℝ) (n i : ℕ) (s : Data real 10) : Prop where
  limit : s.regs 1 = .inl n
  idx : s.regs 2 = .inl i
  one : s.regs 3 = .inl 1
  unit : s.regs 4 = .inr 1
  odd : s.regs 5 = .inr ((2*i:ℕ)+1:ℝ)
  cur : s.regs 6 = .inr (term fact a x i)
  gain : s.regs 7 = .inr (a*x*x)
  sum : s.regs 8 = .inr (primitive (coefficient fact a) i x)

def init : Code real 10 :=
  .seq (.op (.const 2 (.word 0))) <|
  .seq (.op (.const 3 (.word 1))) <|
  .seq (.op (.const 4 (.rational 1))) <|
  .seq (.op (.const 5 (.rational 1))) <|
  .seq (.op (.alu .mul 6 ![0,4])) <|
  .seq (.op (.alu .mul 7 ![7,0])) <|
  .seq (.op (.alu .mul 7 ![7,0])) (.op (.const 8 (.rational 0)))

def divisor (fact : Bool) : Fin 10 := if fact then 9 else 4

def step (fact : Bool) : Code real 10 :=
  .seq (.op (.alu .div 9 ![6,5])) <|
  .seq (.op (.alu .add 8 ![8,9])) <|
  .seq (.op (.alu .add 5 ![5,4])) <|
  .seq (.op (.alu .add 5 ![5,4])) <|
  .seq (.op (.alu .wordAdd 2 ![2,3])) <|
  .seq (.op (.alu .toField 9 ![2])) <|
  .seq (.op (.alu .mul 6 ![6,7])) (.op (.alu .div 6 ![6,divisor fact]))

def program (fact : Bool) : Code real 10 := .seq init (.loop (belowLength 2 1) (step fact))

theorem init_spec (fact : Bool) (arg : s.regs 0 = .inr x) (len : s.regs 1 = .inl n)
    (ratio : s.regs 7 = .inr a) (wide : 1 < 2^w) :
    ∃ t, Exec w init s t 8 ∧ Inv fact a x n 0 t := by
  refine ⟨_,thenDo 7 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 6 (exec_word wide) <| thenDo 5 exec_one <| thenDo 4 exec_one <|
    thenDo 3 (exec_mul (x := x) (y := 1) (by exact arg) rfl) <|
    thenDo 2 (exec_mul (x := a) (y := x) (by exact ratio) (by exact arg)) <|
    thenDo 1 (exec_mul (x := a*x) (y := x) rfl (by exact arg)) exec_zero,
    ⟨len,rfl,rfl,rfl,?_,?_,rfl,?_⟩⟩
  · norm_num; rfl
  · cases fact <;> simp [term,coefficient,Data.set]
  · simp [primitive,Data.set]

theorem step_spec {fact : Bool} (h : Inv fact a x n i s) (fit : i+1 < 2^w) :
    ∃ t, Exec w (step fact) s t 8 ∧ Inv fact a x n (i+1) t := by
  let d : ℝ := (2*i:ℕ)+1
  let v : ℝ := if fact then (↑(i+1:ℕ):ℝ) else 1
  have nz : v ≠ 0 := by unfold v; split <;> positivity
  refine ⟨_,thenDo 7 (exec_div h.cur h.odd (by positivity)) <|
    thenDo 6 (exec_add (x := primitive (coefficient fact a) i x) (y := term fact a x i/d)
      (by exact h.sum) rfl) <|
    thenDo 5 (exec_add (x := d) (y := 1) (by exact h.odd) (by exact h.unit)) <|
    thenDo 4 (exec_add (x := d+1) (y := 1) rfl (by exact h.unit)) <|
    thenDo 3 (exec_wordAdd (u := i) (v := 1) (by exact h.idx) (by exact h.one) fit) <|
    thenDo 2 (exec_toField rfl fit) <|
    thenDo 1 (exec_mul (x := term fact a x i) (y := a*x*x) (by exact h.cur) (by exact h.gain))
      (exec_div (x := term fact a x i * (a*x*x)) rfl (by cases fact; exact h.unit; rfl) nz),
    ⟨h.limit,rfl,h.one,h.unit,?_,?_,h.gain,?_⟩⟩
  · change Sum.inr (α := ℕ) (d+1+1) = _
    congr 1
    unfold d
    push_cast
    ring
  · change Sum.inr (α := ℕ) (term fact a x i * (a*x*x) / v) = _
    exact congrArg Sum.inr (update fact a x i)
  exact congrArg Sum.inr (add_term fact a x i)

theorem spec (fact : Bool) (arg : s.regs 0 = .inr x) (len : s.regs 1 = .inl n)
    (ratio : s.regs 7 = .inr a) (wide : 1 < 2^w) (fit : n < 2^w) :
    ∃ t, Exec w (program fact) s t (10*n+10) ∧
      t.regs 8 = .inr (primitive (coefficient fact a) n x) ∧ t.regs 1 = .inl n ∧ t.mem = s.mem := by
  obtain ⟨u,start,h⟩ := init_spec fact arg len ratio wide
  obtain ⟨t,loop,last⟩ := scanExact 2 1 fit (Inv fact a x n) (fun _ _ g => ⟨g.idx,g.limit⟩) h
    (fun _ _ g lt => step_spec g (Nat.lt_of_le_of_lt lt fit))
  have run : Exec w (program fact) s t (10*n+10) := by
    rw [show 10*n+10 = 8 + (n*(8+2)+2) by omega]
    exact start.seq loop
  exact ⟨_,run,last.sum,last.limit,(Frame.scratch run.within Set.univ (by cases fact <;> decide)).mem_eq⟩

end RAMLib.Approximation.Series
