import Algorithms.Machine.Algebraic.Select
import Algorithms.Matrix.Workspace.Reduce

/-! Strict and inclusive mass at a threshold, followed by a common fractional choice for ties. The key vector contains negated priorities. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def lowerMass : Block := .seq (.op (.alu .neg 10 ![9]))
  (selectField (.test .lt ![7,10]) 8 8 12)

def upperMass : Block := .seq (.op (.alu .neg 10 ![9]))
  (selectField (.test .lt ![10,7]) 8 12 8)

theorem lowerMass_spec (v : ℝ) :
    PairOp lowerMass (.inr v) (.inr 0) (fun d x => if v < -x then d else 0) 4 := by
  refine ⟨by decide,?_⟩
  intro w s d x price zero left right
  let u := s.set 10 (.inr (-x))
  obtain ⟨t,ex,out,_⟩ := selectField_spec 8
    (lt_eval (s := u) (a := 7) (b := 10) (x := v) (y := -x) w price rfl)
    (j := 8) (k := 12) (x := d) (y := 0) left zero
  have run : Exec w lowerMass s t 4 := (exec_neg right).seq ex
  exact ⟨t,run,out,Frame.scratch run.within _ (by decide)⟩

theorem upperMass_spec (v : ℝ) :
    PairOp upperMass (.inr v) (.inr 0) (fun d x => if v ≤ -x then d else 0) 4 := by
  refine ⟨by decide,?_⟩
  intro w s d x price zero left right
  let u := s.set 10 (.inr (-x))
  obtain ⟨t,ex,out,_⟩ := selectField_spec 8
    (lt_eval (s := u) (a := 10) (b := 7) (x := -x) (y := v) w rfl price)
    (j := 12) (k := 8) (x := 0) (y := d) zero left
  have run : Exec w upperMass s t 4 := (exec_neg right).seq ex
  simp only [← not_le,ite_not] at out
  exact ⟨t,run,out,Frame.scratch run.within _ (by decide)⟩

def applyFraction : Block :=
  .seq (.op (.alu .neg 10 ![9])) <| .seq (.op (.copy 8 12)) <|
  .seq (setBitIf (.test .lt ![10,7]) 8 false) (setBitIf (.test .lt ![7,10]) 8 true)

theorem applyFraction_spec (v f : ℝ) :
    PairOp applyFraction (.inr v) (.inr f)
      (fun _ x => if v < -x then 1 else if -x < v then 0 else f) 6 := by
  refine ⟨by decide,?_⟩
  intro w s d x price frac _ right
  let u := (s.set 10 (.inr (-x))).set 8 (.inr f)
  obtain ⟨t,ex,out,fr⟩ := setBitIf_spec false
    (lt_eval (s := u) (a := 10) (b := 7) (x := -x) (y := v) w rfl price)
    (i := 8) (x := f) rfl
  obtain ⟨z,last,ans,_⟩ := setBitIf_spec true
    (lt_eval (a := 7) (b := 10) (x := v) (y := -x) w
      ((fr.reg _ (by decide)).trans price) (fr.reg _ (by decide))) out
  have copy : Exec w (.op (.copy 8 12)) (s.set 10 (.inr (-x))) u 1 := exec_realCopy (a := 12) (u := f) frac
  have run : Exec w applyFraction s z 6 := (exec_neg right).seq (copy.seq (ex.seq last))
  exact ⟨z,run,ans,Frame.scratch run.within _ (by decide)⟩

def fraction (b l u : ℝ) := if u ≤ b then 1 else (b-l)/(u-l)

def divideTies : Block :=
  .branch (.test .lt ![7,9])
    (.seq (.op (.alu .sub 7 ![7,8])) <| .seq (.op (.alu .sub 9 ![9,8]))
      (.op (.alu .div 8 ![7,9]))) (.op (.const 8 (.rational 1)))

theorem divideTies_spec {s : D} {b l u : ℝ} (budget : s.regs 7 = .inr b)
    (lo : s.regs 8 = .inr l)
    (hi : s.regs 9 = .inr u) (le : l ≤ b) :
    ∃ t, ExecWithin w divideTies s t 4 ∧ t.regs 8 = .inr (fraction b l u) ∧
      t.mem = s.mem := by
  have cmp := lt_eval (s := s) (a := 7) (b := 9) (x := b) (y := u)
    w budget hi
  unfold fraction
  split
  next fit =>
    exact ⟨_,⟨3,by decide,.branch_neg (cmp.trans (by simp [not_lt.mpr fit])) exec_one⟩,rfl,rfl⟩
  next no =>
    have ne : u-l ≠ 0 := by linarith
    let t := ((s.set 7 (.inr (b-l))).set 9 (.inr (u-l))).set 8 (.inr ((b-l)/(u-l)))
    have go : Exec (M := real) w (.seq (.op (.alu .sub 7 ![7,8])) <| .seq (.op (.alu .sub 9 ![9,8]))
        (.op (.alu .div 8 ![7,9]))) s t 3 :=
      thenDo 2 (exec_sub budget lo) <| thenDo 1 (exec_sub (x := u) (y := l) hi lo)
        (exec_div (x := b-l) rfl rfl ne)
    exact ⟨t,⟨4,le_rfl,.branch_pos (cmp.trans (by simp [not_le.mp no])) go⟩,rfl,rfl⟩

end
end MatrixAlgorithms.Workspace
