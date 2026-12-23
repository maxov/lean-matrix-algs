import Foundations.Approximation.RelativeRoot
import Algorithms.Numerics.Approximation.Root
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Computing a lower square root at a requested relative accuracy

The input registers hold a nonnegative argument x and tolerance δ. The
program scales x into the unit interval and chooses its own iteration count
from the scaled value. Each bisection doubles a field scale, so no
iteration count has to fit a word. A zero argument uses checkedDiv.
-/
noncomputable section
namespace RAMLib.Approximation.Root
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {w : ℕ} {δ x : ℝ} {s : Data real 10}

private def setup : Code real 10 :=
  .seq (.op (.const 9 (.rational 1))) <|
  .seq (.op (.alu .add 9 ![0,9])) <|
  .seq (.op (.alu .mul 3 ![9,9])) <|
  .seq (.op (.alu .div 0 ![0,3])) <|
  .seq (.op (.alu .mul 1 ![1,0])) <|
  .seq (.op (.const 3 (.rational 1))) <|
  .seq (checkedDiv 3 1 4) (.op (.const 2 (.rational 1)))

private theorem setup_spec (hx : 0 ≤ x)
    (arg : s.regs 0 = .inr x) (tol : s.regs 1 = .inr δ) :
    ∃ d, Exec w setup s d 11 ∧ d.regs 0 = .inr (normalized x) ∧
      d.regs 3 = .inr (1 / (δ * normalized x)) ∧ d.regs 2 = .inr 1 ∧ d.regs 9 = .inr (x+1) := by
  let a := ((s.set 9 (.inr 1)).set 9 (.inr (x+1))).set 3 (.inr ((x+1)*(x+1)))
  let b := ((a.set 0 (.inr (normalized x))).set 1 (.inr (δ * normalized x))).set 3 (.inr 1)
  obtain ⟨t,div,res,_,safe⟩ := checkedDiv_spec (s := b) (a := 3) (b := 1) (flag := 4)
    (x := 1) (y := δ * normalized x) w rfl rfl (by decide) (by decide)
  refine ⟨_, thenDo 10 exec_one <| thenDo 9 (exec_add (x := x) (y := 1) (by exact arg) rfl) <|
    thenDo 8 (exec_mul (x := x+1) (y := x+1) rfl rfl) <|
    thenDo 7 (exec_div (x := x) (y := (x+1)*(x+1)) (by exact arg) rfl (by positivity)) <|
    thenDo 6 (exec_mul (x := δ) (y := normalized x) (by exact tol) rfl) <|
    thenDo 5 exec_one (div.seq exec_one),safe.reg 0 (by decide),res,rfl,
    safe.reg 9 (by decide)⟩

private def beginSearch : Code real 10 :=
  .seq (.op (.const 4 (.rational 0))) <|
    .seq (.op (.const 5 (.rational (1/2)))) (.op (.const 6 (.rational (1/2))))

private def refineStep : Code real 10 :=
  .seq bisect (.op (.alu .add 2 ![2,2]))

private def guard : Cond real 10 := .test .lt ![2,3]

def relativeCode : Code real 10 :=
  .seq setup <| .seq beginSearch <| .seq (.loop guard refineStep) <|
  .seq bisect (.op (.alu .mul 0 ![4,9]))

def relativeCost (δ x : ℝ) := 9 * bits δ x + 23

private structure Search (x δ : ℝ) (i : ℕ) (s : Data real 10) : Prop extends
    Approx (normalized x) i s where
  power : s.regs 2 = .inr (2^i)
  cut : s.regs 3 = .inr (1 / (δ * normalized x))

private theorem guard_spec {i : ℕ} (h : Search x δ i s) (w : ℕ) :
    guard.eval w s = some (decide (i < bits δ x)) := by
  have cut : (2:ℝ)^i < 1 / (δ * normalized x) ↔ i < bits δ x := by
    rw [bits,Nat.lt_clog_iff_pow_lt Nat.one_lt_two,Nat.lt_ceil]
    simp
  exact (lt_eval w h.power h.cut).trans (by simp only [cut])

private theorem refine_spec {i : ℕ} (h : Search x δ i s) (w : ℕ) :
    ∃ t, Exec w refineStep s t 7 ∧ Search x δ (i+1) t := by
  obtain ⟨t,go,a,f⟩ := bisect_spec h.toApprox w
  have p := (f.reg 2 (by decide)).trans h.power
  refine ⟨_,go.seq (exec_add p p),⟨⟨a.arg,a.cur,a.delta,a.ratio⟩,?_,(f.reg _ (by decide)).trans h.cut⟩⟩
  rw [pow_succ,mul_two]
  rfl

theorem relative_spec (hx : 0 ≤ x) (arg : s.regs 0 = .inr x)
    (tol : s.regs 1 = .inr δ) (w : ℕ) :
    ∃ t, Exec w relativeCode s t (relativeCost δ x) ∧ t.regs 0 = .inr (relative δ x) ∧
      t.mem = s.mem := by
  obtain ⟨a,start,q,cut,one,scale⟩ := setup_spec (w := w) hx arg tol
  have init : ∃ d, Exec w beginSearch a d 3 ∧ Search x δ 0 d := by
    refine ⟨_,thenDo 2 exec_zero <| (exec_rational w (1/2)).seq (exec_rational w (1/2)),
      ⟨⟨q,rfl,?_,?_⟩,?_,cut⟩⟩
    all_goals norm_num [Data.set,half,one]
  obtain ⟨d,initRun,ready⟩ := init
  obtain ⟨e,loop,done⟩ := iterateExact guard (Nat.zero_le (bits δ x)) (Search x δ)
    (fun _ _ h _ => guard_spec h w) ready (fun _ _ h _ => refine_spec h w)
  obtain ⟨f,last,out,_⟩ := bisect_spec done.toApprox w
  have saved : f.regs 9 = .inr (x+1) :=
    (Frame.saved (initRun.seq (loop.seq last)).within 9 rfl).trans scale
  have exec : Exec w relativeCode s (f.set 0 (.inr (relative δ x))) (relativeCost δ x) := by
    rw [show relativeCost δ x = 11+(3+(((bits δ x - 0)*(7+2)+2)+(6+1))) by
      unfold relativeCost; omega]
    exact start.seq (initRun.seq (loop.seq (last.seq (exec_mul out.cur saved))))
  exact ⟨_,exec,rfl,(Frame.scratch exec.within Set.univ (by decide)).mem_eq⟩

end RAMLib.Approximation.Root
