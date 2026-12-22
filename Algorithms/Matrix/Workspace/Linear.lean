import Algorithms.Matrix.Vector.Axpy
import Algorithms.Matrix.Workspace.Pointwise

/-! Scaling, addition of a multiple and scaled residuals on resident vectors. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

variable {c : ℝ}

def rescale (p q : Slot) (i : Page) : Workspace.Program :=
  invokeWith [(1,33),(2,p),(4,slot i),(7,q)] Kernel.scale

theorem rescale_spec (h : Ready w a s) (len : get s p = .inl n) (rate : get s q = .inr c)
    (v : Stored a s i x) :
    ∃ t, ExecWithin w (rescale p q i) s t (4+(1+(n*8+2))) ∧
      Stored a t i (c • x) ∧ Changed a s t i := by
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) v.size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨one,num,dest,coeff,_⟩ := setup
  have := h.room i
  have := v.size
  obtain ⟨t,run,_,out,_,rest⟩ := Kernel.scale_spec (x := x) ⟨one,num.trans len⟩ dest
    (coeff.trans rate) (by omega : n < 2^w) (by omega)
    (fun z => (congrFun mem _).trans (v.data z))
  exact ⟨t,run.within,out,rest⟩

def addScaled (p q : Slot) (i j : Page) : Workspace.Program :=
  invokeWith [(1,33),(2,p),(4,slot i),(5,slot j),(15,q)] Kernel.axpy

theorem addScaled_spec (h : Ready w a s) (len : get s p = .inl n) (rate : get s q = .inr c)
    (left : Stored a s i x) (right : Stored a s j y) :
    ∃ t, ExecWithin w (addScaled p q i j) s t (5+(1+(n*11+2))) ∧
      Stored a t i (x+c • y) ∧ Changed a s t i := by
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) left.size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr] at setup
  obtain ⟨one,num,dest,src,coeff,_⟩ := setup
  have := h.room i
  have := h.room j
  have := left.size
  have safe : base a j+n ≤ base a i ∨ base a i ≤ base a j := by
    rcases lt_or_ge j i with lt|ge
    · exact .inl ((Nat.add_le_add_left this.le _).trans (apart a lt))
    exact .inr (Nat.add_le_add_left (Nat.mul_le_mul_right _ ge) _)
  obtain ⟨t,run,_,out,_,rest⟩ := Kernel.axpy_spec (x := x) (y := y) ⟨one,num.trans len⟩ dest src
    (coeff.trans rate) (by omega : n < 2^w) (by omega) (by omega) safe
    (fun z => (congrFun mem _).trans (left.data z)) (fun z => (congrFun mem _).trans (right.data z))
  exact ⟨t,run.within,out,rest⟩

def scaledDiff : Block := .seq (.op (.alu .sub 8 ![8,9])) (.op (.alu .mul 8 ![7,8]))

theorem scaledDiff_spec (c : ℝ) (d : ℕ ⊕ ℝ) :
    PairOp scaledDiff (.inr c) d (fun x y => c*(x-y)) 2 := by
  refine ⟨by decide,?_⟩
  intro w s x y rate _ left right
  have run : Exec w scaledDiff s _ 2 :=
    thenDo 1 (exec_sub left right) (exec_mul (x := c) (y := x-y) (by exact rate) rfl)
  exact ⟨_,run,rfl,Frame.scratch run.within _ (by decide)⟩

end
end MatrixAlgorithms.Workspace
