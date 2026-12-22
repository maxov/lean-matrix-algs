import Algorithms.Machine.Algebraic.Winner
import Algorithms.Machine.Algebraic.Equality
import Algorithms.Matrix.Workspace.Pointwise

/-! Pointwise affine operations and scaling by a key-dependent coefficient. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def subtractMultiple : Block :=
  .seq (.op (.alu .mul 10 ![7,9])) (.op (.alu .sub 8 ![8,10]))

theorem subtractMultiple_spec (c : ℝ) (d : ℕ ⊕ ℝ) :
    PairOp subtractMultiple (.inr c) d (fun x y => x-c*y) 2 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff _ left right
  have run : Exec w subtractMultiple s _ 2 := thenDo 1 (exec_mul coeff right)
    (exec_sub (x := x) (y := c*y) (by exact left) rfl)
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

def multipleSub : Block :=
  .seq (.op (.alu .mul 10 ![7,9])) (.op (.alu .sub 8 ![10,8]))

theorem multipleSub_spec (c : ℝ) (d : ℕ ⊕ ℝ) :
    PairOp multipleSub (.inr c) d (fun x y => c*y-x) 2 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff _ left right
  have run : Exec w multipleSub s _ 2 := thenDo 1 (exec_mul coeff right)
    (exec_sub (x := c*y) (y := x) rfl (by exact left))
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

def scaledProduct : Block :=
  .seq (.op (.alu .mul 10 ![7,8])) (.op (.alu .mul 8 ![9,10]))

theorem scaledProduct_spec (c : ℝ) (d : ℕ ⊕ ℝ) :
    PairOp scaledProduct (.inr c) d (fun x y => y*(c*x)) 2 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff _ left right
  have run : Exec w scaledProduct s _ 2 := thenDo 1 (exec_mul coeff left)
    (exec_mul (x := y) (y := c*x) (by exact right) rfl)
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

/-- A zero key leaves its value unchanged. -/
def scaleMarked : Block :=
  .seq (.op (.alu .mul 10 ![7,8])) <| .seq (replaceIf (.test .eq ![9,12]) 10 8)
    (.op (.copy 8 10))

theorem scaleMarked_spec (c : ℝ) :
    PairOp scaleMarked (.inr c) (.inr 0) (fun x y => if y = 0 then x else c*x) 4 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff zero left right
  let u := s.set 10 (.inr (c*x))
  have test := eq_eval w (show u.regs 9 = .inr y from right) (show u.regs 12 = .inr 0 from zero)
  obtain ⟨t,ex,out,_⟩ := replaceIf_spec (show u.regs 10 = .inr (c*x) from rfl)
    (show u.regs 8 = .inr x from left) test
  have run : Exec w scaleMarked s _ 4 :=
    (exec_mul coeff left).seq (ex.seq (exec_realCopy (b := 8) out))
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

def scaleUnmarked : Block :=
  .seq (.op (.alu .mul 10 ![7,8])) <| .seq (.op (.copy 8 12))
    (replaceIf (.test .eq ![9,12]) 8 10)

theorem scaleUnmarked_spec (c : ℝ) :
    PairOp scaleUnmarked (.inr c) (.inr 0) (fun x y => if y = 0 then c*x else 0) 4 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff zero left right
  let u := (s.set 10 (.inr (c*x))).set 8 (.inr 0)
  have test := eq_eval w (show u.regs 9 = .inr y from right) (show u.regs 12 = .inr 0 from zero)
  obtain ⟨t,ex,out,_⟩ := replaceIf_spec (show u.regs 8 = .inr 0 from rfl)
    (show u.regs 10 = .inr (c*x) from rfl) test
  have copy : Exec w (.op (.copy 8 12)) (s.set 10 (.inr (c*x))) u 1 :=
    exec_realCopy (a := 12) (u := 0) zero
  have run : Exec w scaleUnmarked s t 4 := (exec_mul coeff left).seq (copy.seq ex)
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

def replaceOnZero : Block := replaceIf (.test .eq ![9,12]) 8 7

theorem replaceOnZero_spec (c : ℝ) :
    PairOp replaceOnZero (.inr c) (.inr 0) (fun x y => if y = 0 then c else x) 2 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff zero left right
  obtain ⟨t,ex,out,_⟩ := replaceIf_spec left coeff (eq_eval w right zero)
  exact ⟨_,ex,out,Frame.scratch ex.within _ (by decide)⟩

def complementIfNegative : Block :=
  .seq (.op (.const 10 (.rational 1))) <| .seq (.op (.alu .sub 10 ![10,8]))
    (replaceIf (.test .lt ![7,12]) 8 10)

theorem complementIfNegative_spec (c : ℝ) :
    PairOp complementIfNegative (.inr c) (.inr 0)
      (fun x _ => if c < 0 then 1-x else x) 4 := by
  refine ⟨by decide,?_⟩
  intro w s x y coeff zero left _
  let u := s.set 10 (.inr 1)
  let d := u.set 10 (.inr (1-x))
  have test := lt_eval (s := d) (a := 7) (b := 12) (x := c) (y := 0) w coeff zero
  obtain ⟨t,ex,out,_⟩ := replaceIf_spec (show d.regs 8 = .inr x from left)
    (show d.regs 10 = .inr (1-x) from rfl) test
  have sub : Exec w (.op (.alu .sub 10 ![10,8])) u d 1 :=
    exec_sub (x := 1) (y := x) rfl left
  have run : Exec w complementIfNegative s t 4 := exec_one.seq (sub.seq ex)
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

end
end MatrixAlgorithms.Workspace
