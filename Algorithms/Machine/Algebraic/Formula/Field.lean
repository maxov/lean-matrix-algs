module
public import Algorithms.Machine.Algebraic.Formula.Compile

/-! Field notation and total conditional expressions. Both arms
are evaluated, so the price depends only on the word parameter. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Formula.Expr

instance : Add Expr := ⟨bin .add⟩
instance : Sub Expr := ⟨bin .sub⟩
instance : Mul Expr := ⟨bin .mul⟩
instance : Div Expr := ⟨bin .div⟩

def ifLT (a b x y : Expr) : Expr :=
  let bit := call negative (a - b)
  bit*x + (num 1-bit)*y

variable (n : ℕ) (v : Fin 6 → ℝ) (a b x y : Expr)
@[simp] theorem add_eval : (a+b).eval n v = a.eval n v + b.eval n v := rfl
@[simp] theorem sub_eval : (a-b).eval n v = a.eval n v - b.eval n v := rfl
@[simp] theorem mul_eval : (a*b).eval n v = a.eval n v * b.eval n v := rfl
@[simp] theorem div_eval : (a/b).eval n v = a.eval n v / b.eval n v := rfl
@[simp] theorem num_eval (q : ℚ) : (num q).eval n v = q := rfl
@[simp] theorem input_eval (i : Fin 6) : (input i).eval n v = v i := rfl

@[simp] theorem ifLT_eval : (ifLT a b x y).eval n v =
    if a.eval n v < b.eval n v then x.eval n v else y.eval n v := by
  have aux : (call negative (a-b)).eval n v =
      if a.eval n v < b.eval n v then 1 else 0 := by
    change (if a.eval n v - b.eval n v < 0 then (1:ℝ) else 0) = _
    simp only [sub_neg]
  by_cases h : a.eval n v < b.eval n v <;> simp [ifLT,aux,h]

end RAMLib.Algebraic.Formula.Expr
