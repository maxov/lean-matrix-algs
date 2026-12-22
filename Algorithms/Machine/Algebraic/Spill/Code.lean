module
public import Algorithms.Machine.Algebraic.Spill.Access
public import Algorithms.Machine.Program.Lowering

/-! Compile the field and word operations of an algebraic RAM.
Both inputs are read before writing a result, including when
the destination is also an operand. -/
@[expose] public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {r w v p : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) 6} {frame : ℕ → ℕ ⊕ K}

def operands (a b : Fin r) : Code M 6 := .seq (fetch 3 a) (fetch 4 b)

def first (o : Operation) : Fin o.arity := ⟨0,by cases o <;> decide⟩
def last (o : Operation) : Fin o.arity := ⟨o.arity-1,by cases o <;> decide⟩

def inputs (o : Operation) (i : Fin o.arity) : Fin 6 := if i.val = 0 then 3 else 4

def step : Op M r → Code M 6
  | .const d c => .seq (.op (.const 5 c)) (save d)
  | .copy d i => .seq (fetch 5 i) (save d)
  | .alu o d args => .seq (operands (args (first o)) (args (last o)))
      (.seq (.op (.alu o 5 (inputs o))) (save d))
  | .load d a => .seq (fetch 3 a) (.seq (loadAt 5 2 1 3) (save d))
  | .store a i => .seq (operands a i) (storeAt 4 2 1 3)

def prepare : Cond M r → Code M 6
  | .test _ args => operands (args 0) (args 1)

def test : Cond M r → Cond M 6
  | .test t _ => .test t ![3,4]

def compiler : Lowering (Op M r) (Cond M r) (Op M 6) (Cond M 6) :=
  ⟨step,prepare,test⟩

theorem size (c : Code M r) : (compiler.compile c).size ≤ 10*c.size := by
  apply Lowering.size _ 9
  · intro a
    cases a <;> exact of_decide_eq_true rfl
  intro b
  cases b
  exact of_decide_eq_true rfl

end RAMLib.Algebraic.Spill
