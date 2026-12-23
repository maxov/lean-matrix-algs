import Foundations.Approximation.RelativeRoot
import Algorithms.Numerics.Approximation.Root
import Computation.IntegerSearch.FieldLog

/-!
# Computing a lower square root at a requested relative accuracy

The input registers hold a nonnegative argument x and tolerance δ. The
program scales x into the unit interval and chooses its own iteration count
from the scaled value. The division for a zero argument uses checkedDiv.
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
  .seq (checkedDiv 3 1 4) (.op (.const 2 (.word 1)))

private theorem setup_spec (hx : 0 ≤ x) (wide : 1 < 2^w)
    (arg : s.regs 0 = .inr x) (tol : s.regs 1 = .inr δ) :
    ∃ d, Exec w setup s d 11 ∧ d.regs 0 = .inr (normalized x) ∧
      d.regs 3 = .inr (1 / (δ * normalized x)) ∧ d.regs 2 = .inl 1 ∧ d.regs 9 = .inr (x+1) := by
  let a := ((s.set 9 (.inr 1)).set 9 (.inr (x+1))).set 3 (.inr ((x+1)*(x+1)))
  let b := ((a.set 0 (.inr (normalized x))).set 1 (.inr (δ * normalized x))).set 3 (.inr 1)
  obtain ⟨t,div,res,_,safe⟩ := checkedDiv_spec (s := b) (a := 3) (b := 1) (flag := 4)
    (x := 1) (y := δ * normalized x) w rfl rfl (by decide) (by decide)
  refine ⟨_, thenDo 10 exec_one <| thenDo 9 (exec_add (x := x) (y := 1) (by exact arg) rfl) <|
    thenDo 8 (exec_mul (x := x+1) (y := x+1) rfl rfl) <|
    thenDo 7 (exec_div (x := x) (y := (x+1)*(x+1)) (by exact arg) rfl (by positivity)) <|
    thenDo 6 (exec_mul (x := δ) (y := normalized x) (by exact tol) rfl) <|
    thenDo 5 exec_one (div.seq (exec_word wide)),safe.reg 0 (by decide),res,rfl,
    safe.reg 9 (by decide)⟩

def relativeCode : Code real 10 :=
  .seq setup <| .seq (fieldClog 3 2 4 1) <|
  .seq (.op (.alu .wordAdd 1 ![1,2])) <| .seq unary.code (.op (.alu .mul 0 ![0,9]))

def relativeCost (δ x : ℝ) := 13 * bits δ x + 34

theorem relative_spec (hx : 0 ≤ x) (arg : s.regs 0 = .inr x)
    (tol : s.regs 1 = .inr δ) (fit : bits δ x + 1 < 2^w) :
    ∃ t, Exec w relativeCode s t (relativeCost δ x) ∧ t.regs 0 = .inr (relative δ x) ∧
      t.mem = s.mem := by
  obtain ⟨a,start,q,cut,one,scale⟩ := setup_spec hx (by omega : 1 < 2^w) arg tol
  obtain ⟨b,count,val,_,safe⟩ := fieldClog_spec (value := 4) (count := 1) cut one
    (show bits δ x < 2^w by omega) (by decide) (by decide) (by decide)
  have inc := exec_wordAdd (dst := 1) val ((safe.reg 2 (by decide)).trans one) fit
  let c := b.set 1 (.inl (bits δ x+1))
  have qb : c.regs 0 = .inr (normalized x) := (safe.reg 0 (by decide)).trans q
  obtain ⟨d,run,out,_,_⟩ := unary.spec (s := c) (n := bits δ x + 1) qb rfl (by omega) fit
  have shift : d.regs 9 = .inr (x+1) := (Frame.saved run.within 9 (by decide)).trans
    ((safe.reg 9 (by decide)).trans scale)
  have endStep := exec_mul (w := w) (dst := 0) out shift
  have exec : Exec w relativeCode s (Data.set d 0 (.inr (relative δ x))) (relativeCost δ x) := by
    rw [show relativeCost δ x =
      11 + (4 * bits δ x + 4 + (1 + (unary.cost (bits δ x+1) + 1))) by
        simp only [relativeCost, unary]; omega]
    exact start.seq (count.seq (inc.seq (run.seq endStep)))
  exact ⟨_,exec,rfl,(Frame.scratch exec.within Set.univ (by decide)).mem_eq⟩

end RAMLib.Approximation.Root
