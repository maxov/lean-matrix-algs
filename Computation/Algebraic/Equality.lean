module
public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured

/-! Field and address equality tests, including the admissibility checks on both machine words. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w : ℕ} {s : Data (model K less) r} {a b : Fin r}

theorem eq_eval {x y : K} (w : ℕ) (ha : s.regs a = .inr x) (hb : s.regs b = .inr y) :
    (Cond.test (M := model K less) .eq ![a,b]).eval w s = some (decide (x = y)) := by
  simp [Cond.eval,model,admissible,evalTest,Fin.forall_fin_two,ha,hb]

theorem wordEq_eval {x y : ℕ} (fx : x < 2^w) (fy : y < 2^w)
    (ha : s.regs a = .inl x) (hb : s.regs b = .inl y) :
    (Cond.test (M := model K less) .wordEq ![a,b]).eval w s = some (decide (x = y)) := by
  simp [Cond.eval,model,admissible,evalTest,Fin.forall_fin_two,ha,hb,fx,fy]

end RAMLib.Algebraic
