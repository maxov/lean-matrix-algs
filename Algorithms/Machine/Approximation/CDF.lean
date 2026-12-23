import Algorithms.Machine.Approximation.Unary
import Algorithms.Foundations.Approximation.Arctan
import Algorithms.Foundations.Approximation.Gaussian

/-! Two CDFs in the bounded-register expression language. The code is
independent of precision. Input zero is the argument and input one
is the Gaussian truncation radius. -/
noncomputable section
namespace RAMLib.Approximation.CDF
open RAMLib.Algebraic.Formula Expr
variable {n b : ℕ} {v : Fin 6 → ℝ}

def arc (x : Expr) := call (Series.unary false (-1)) x
def half := num 1 / num 2
def quarter := num 2 * arc half - arc (num 1 / num 7)
def small (x : Expr) := ifLT half x (quarter - arc ((num 1-x)/(num 1+x))) (arc x)
def unit (x : Expr) := small x / (num 4*quarter)
def positive (x : Expr) := ifLT (num 1) x (half - unit (num 1/x)) (unit x)
def cauchy := half + ifLT (input 0) (num 0) (num 0-positive (num 0-input 0)) (positive (input 0))

theorem arc_eval (x : Expr) : (arc x).eval n v = Arctan.series n (x.eval n v) := by
  change primitive (Series.coefficient false ((-1:ℚ):ℝ)) n _ = _
  norm_num [Series.coefficient,Arctan.series]
  rfl

theorem unit_eval (x : Expr) : (unit x).eval n v = Arctan.unit n (x.eval n v) := by
  norm_num [unit,small,quarter,half,arc_eval,Arctan.unit,Arctan.small,Arctan.quarter]
  split_ifs <;> first | rfl | linarith

theorem positive_eval (x : Expr) : (positive x).eval n v = Arctan.positive n (x.eval n v) := by
  norm_num [positive,half,unit_eval,Arctan.positive]
  split_ifs <;> first | rfl | linarith

theorem cauchy_eval : cauchy.eval (b+4) v = 1/2 + Arctan.normalized b (v 0) := by
  norm_num [cauchy,half,positive_eval,Arctan.normalized]

def bell (x : Expr) := call (Series.unary true (-(1/2))) x
def mass (x : Expr) :=
  bell (ifLT (input 1) x (input 1) x) / (num 2 * bell (input 1))
def normal := ifLT (input 0) (num 0) (half-mass (num 0-input 0)) (half+mass (input 0))

theorem bell_eval (x : Expr) : (bell x).eval (terms (n^2) (2*n)) v =
    Gaussian.series n (x.eval (terms (n^2) (2*n)) v) := by
  change primitive (Series.coefficient true ((-(1/2):ℚ):ℝ)) _ _ = _
  norm_num [Series.coefficient,Gaussian.series]
  rfl

theorem mass_eval (h : v 1 = n) (x : Expr) : (mass x).eval (terms (n^2) (2*n)) v =
    Gaussian.positive n (x.eval (terms (n^2) (2*n)) v) := by
  norm_num [mass,bell_eval,Gaussian.positive,h,min_def]
  split_ifs <;> first | rfl | linarith

theorem normal_eval (h : v 1 = ↑(b+3:ℕ)) :
    normal.eval (terms ((b+3)^2) (2*(b+3))) v = Gaussian.cdf b (v 0) := by
  norm_num [normal,half,mass_eval h,Gaussian.cdf]

theorem room : cauchy.depth ≤ 16 ∧ normal.depth ≤ 16 := by decide

theorem price (n : ℕ) : cauchy.cost n ≤ 1000*(n+1) ∧ normal.cost n ≤ 1000*(n+1) := by
  have ca (x y : Expr) : x+y = bin .add x y := rfl
  have cs (x y : Expr) : x-y = bin .sub x y := rfl
  have cm (x y : Expr) : x*y = bin .mul x y := rfl
  have cd (x y : Expr) : x/y = bin .div x y := rfl
  simp only [cauchy,normal,mass,bell,positive,unit,small,quarter,half,arc,ifLT,
    ca,cs,cm,cd,
    Expr.cost,Binary.cost,Series.unary,negative]
  constructor <;> omega

end RAMLib.Approximation.CDF
