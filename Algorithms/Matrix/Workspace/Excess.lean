import Algorithms.Machine.Algebraic.Select
import Algorithms.Matrix.Workspace.Reduce

/-! Reduce the positive parts of coordinate differences. A zero result certifies every inequality. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def over : Block := .seq (.op (.alu .sub 8 ![8,9])) (takeMax 8 12)

theorem over_spec (d : ℕ ⊕ ℝ) :
    PairOp over d (.inr 0) (fun x y => max (x-y) 0) 3 := by
  refine ⟨by decide,?_⟩
  intro w s x y _ zero left right
  let u := s.set 8 (.inr (x-y))
  obtain ⟨t,ex,out,_⟩ := takeMax_spec w (show u.regs 8 = .inr (x-y) from rfl)
    (show u.regs 12 = .inr 0 from zero)
  have run : Exec w over s t 3 := (exec_sub left right).seq ex
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

def absOver : Block :=
  .seq (.op (.alu .neg 10 ![8])) <| .seq (takeMax 8 10) over

theorem absOver_spec (d : ℕ ⊕ ℝ) :
    PairOp absOver d (.inr 0) (fun x y => max (|x|-y) 0) 6 := by
  refine ⟨by decide,?_⟩
  intro w s x y v zero left right
  let u := s.set 10 (.inr (-x))
  obtain ⟨m,ex,out,e⟩ := takeMax_spec w (show u.regs 8 = .inr x from left)
    (show u.regs 10 = .inr (-x) from rfl)
  rw [← abs_eq_max_neg] at out
  obtain ⟨t,pass,res,_⟩ := (over_spec d).2 (w := w) m _ _
    ((e.reg _ (by decide)).trans v) ((e.reg _ (by decide)).trans zero)
    out ((e.reg _ (by decide)).trans right)
  have run : Exec w absOver s t 6 := (exec_neg left).seq (ex.seq pass)
  exact ⟨_,run,res,Frame.scratch run.within _ (by decide)⟩

end
end MatrixAlgorithms.Workspace
