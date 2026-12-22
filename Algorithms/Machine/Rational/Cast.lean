module
public import Algorithms.Machine.Algebraic.Order
public import CslibFrontier.Computability.Program.Map

/-! Exact change of the scalar field between rational inputs and their
real images. Both machines use Frontier's own partial operations. -/
@[expose] public section
namespace RAMLib.Algebraic.Rational
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {r w : ℕ}

def value : ℕ ⊕ ℚ → ℕ ⊕ ℝ
  | .inl i => .inl i
  | .inr x => .inr x

theorem injective : Function.Injective value := by
  intro a b h
  cases a <;> cases b <;> simp_all [value]

@[simp] theorem fits (v : ℕ ⊕ ℚ) : admissible w (value v) = admissible w v := by
  cases v <;> rfl

@[simp] theorem addr (v : ℕ ⊕ ℚ) : address w (value v) = address w v := by
  cases v <;> rfl

theorem literal (c : Const) :
    (constant (K := ℚ) c).map value = constant (K := ℝ) c := by
  cases c with
  | word => rfl
  | rational q =>
    have h := q.den_pos
    simp [constant,value,show (q.den : ℚ) ≠ 0 by positivity,show (q.den : ℝ) ≠ 0 by positivity]

theorem operation (o : Operation) (xs : Fin o.arity → ℕ ⊕ ℚ) :
    (evalOp o xs).map value = evalOp o (value ∘ xs) := by
  cases o
  all_goals
    cases x : xs 0
    all_goals cases y : xs 1
    all_goals simp [evalOp,value, *]
  all_goals split <;> simp [value]

theorem comparison (o : Test) (xs : Fin 2 → ℕ ⊕ ℚ) :
    evalTest (fun a b => some (decide (a < b))) o xs =
      evalTest (fun a b => some (decide (a < b))) o (value ∘ xs) := by
  cases o <;> cases x : xs 0 <;> cases y : xs 1 <;>
    simp [evalTest,value,x,y]

def data (x : Data (ordered ℚ) r) : Data real r :=
  ⟨value ∘ x.regs,value ∘ x.mem⟩

@[simp] theorem set (x : Data (ordered ℚ) r) (i : Fin r) (v : ℕ ⊕ ℚ) :
    data (x.set i v) = (data x).set i (value v) := by
  ext j <;> simp [data,Data.set,Function.update_apply]
  split <;> rfl

@[simp] theorem write (x : Data (ordered ℚ) r) (i : ℕ) (v : ℕ ⊕ ℚ) :
    data (x.write i v) = (data x).write i (value v) := by
  ext j <;> simp [data,Data.write,Function.update_apply]
  split <;> rfl

variable {K L : Type} [Field K] [LinearOrder K] [Field L] [LinearOrder L]

/-- Retain the literal syntax, operation and register indices. -/
def op : Op (ordered K) r → Op (ordered L) r
  | .const d c => .const d c
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d a => .load d a
  | .store a s => .store a s

def test : Cond (ordered K) r → Cond (ordered L) r
  | .test f args => .test f args

@[simp] theorem op_op (L : Type) [Field L] [LinearOrder L] (o : Op (ordered K) r) : op (op (L := L) o) = o := by cases o <;> rfl

@[simp] theorem test_test (L : Type) [Field L] [LinearOrder L] (t : Cond (ordered K) r) : test (test (L := L) t) = t := by cases t; rfl

@[simp] theorem regs (x : Data (ordered ℚ) r) (i : Fin r) :
    (data x).regs i = value (x.regs i) := rfl

@[simp] theorem mem (x : Data (ordered ℚ) r) (i : ℕ) :
    (data x).mem i = value (x.mem i) := rfl

theorem test_eval (w : ℕ) (c : Cond (ordered ℚ) r) (x : Data (ordered ℚ) r) :
    (test (L := ℝ) c).eval w (data x) = c.eval w x := by
  cases c with
  | test f a =>
    simp only [test,Cond.eval,ordered,model,Function.comp_apply,regs,fits]
    exact if_congr Iff.rfl (comparison f (x.regs ∘ a)).symm rfl

theorem op_eval (w : ℕ) (o : Op (ordered ℚ) r) (x : Data (ordered ℚ) r) :
    (op (L := ℝ) o).eval w (data x) = (o.eval w x).map data := by
  have result (d : Fin r) (u : Option (ℕ ⊕ ℚ)) :
      (u.map value).bind ((data x).put w d) = (u.bind (x.put w d)).map data := by
    cases u with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_some,Data.put,real,ordered,model,fits]
      split <;> simp
  cases o with
  | const d c => exact (congrArg (fun z => Option.bind z ((data x).put w d))
      (literal c).symm).trans (result d _)
  | copy d i =>
    simp only [op,Op.eval,Data.move,real,ordered,model,regs,fits]
    split <;> simp
  | alu f d a =>
    simp only [op,Op.eval,real,ordered,model,Function.comp_apply,regs,fits]
    split
    · exact (congrArg (fun z => Option.bind z ((data x).put w d))
        (operation f (x.regs ∘ a)).symm).trans (result d _)
    · rfl
  | load d a =>
    simp only [op,Op.eval,real,ordered,model,regs,addr]
    cases address w (x.regs a) with
    | none => rfl
    | some i =>
      simp only [Option.bind_some,Data.move,mem,fits]
      split <;> simp
  | store a i =>
    simp only [op,Op.eval,real,ordered,model,regs,fits,addr]
    cases address w (x.regs a) with
    | none => rfl
    | some j =>
      simp only [Option.bind_some]
      split <;> simp

theorem exec {p : Code (ordered ℚ) r} {x y : Data (ordered ℚ) r} {n : ℕ}
    (h : Exec w p x y n) :
    Exec (M := real) w (p.map op test) (data x) (data y) n := by
  refine Cslib.Program.Exec.map (I := instructionSet (M := ordered ℚ) w r)
    (J := instructionSet (M := real) w r) (state := data) ?_ ?_ h ?_
  · intro a s t ha
    exact (op_eval w a s).trans (by rw [show a.eval w s = some t from ha]; rfl)
  · intro t s
    exact iff_of_eq (congrArg (· = some true) (test_eval w t s))
  · intro _ t s hs
    exact (test_eval w t s).trans hs

end
end RAMLib.Algebraic.Rational
end
