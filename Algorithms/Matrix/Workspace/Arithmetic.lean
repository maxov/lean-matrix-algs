import Algorithms.Machine.Algebraic.Winner
import Algorithms.Matrix.Workspace.Band

/-! Field arithmetic on saved registers. The destination can also be either input. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

variable {c d : ℝ}

def mulTo (r p q : Slot) : Program :=
  .op (.alu .mul (saved 24 r) ![saved 24 p,saved 24 q])

theorem mulTo_spec (w : ℕ) (r : Slot) (x : get s p = .inr c) (y : get s q = .inr d) :
    Exec w (mulTo r p q) s (put s r (c*d)) 1 :=
  exec_mul (s := s) (a := saved 24 p) (b := saved 24 q) x y

def subTo (r p q : Slot) : Program :=
  .op (.alu .sub (saved 24 r) ![saved 24 p,saved 24 q])

theorem subTo_spec (w : ℕ) (r : Slot) (x : get s p = .inr c) (y : get s q = .inr d) :
    Exec w (subTo r p q) s (put s r (c-d)) 1 :=
  exec_sub (s := s) (a := saved 24 p) (b := saved 24 q) x y

def addTo (r p q : Slot) : Program :=
  .op (.alu .add (saved 24 r) ![saved 24 p,saved 24 q])

theorem addTo_spec (w : ℕ) (r : Slot) (x : get s p = .inr c) (y : get s q = .inr d) :
    Exec w (addTo r p q) s (put s r (c+d)) 1 :=
  exec_add (s := s) (a := saved 24 p) (b := saved 24 q) x y

def divTo (r p q : Slot) : Program :=
  .op (.alu .div (saved 24 r) ![saved 24 p,saved 24 q])

theorem divTo_spec (w : ℕ) (r : Slot) (x : get s p = .inr c) (y : get s q = .inr d) (ne : d ≠ 0) :
    Exec w (divTo r p q) s (put s r (c/d)) 1 :=
  exec_div (s := s) (a := saved 24 p) (b := saved 24 q) x y ne

def moveTo (r p : Slot) : Program := .op (.copy (saved 24 r) (saved 24 p))

theorem moveTo_spec (w : ℕ) (r : Slot) (x : get s p = .inr c) :
    Exec w (moveTo r p) s (put s r c) 1 :=
  exec_realCopy (s := s) (a := saved 24 p) x

def maxTo (r p q : Slot) : Program :=
  .branch (.test .lt ![saved 24 q,saved 24 p]) (moveTo r p) (moveTo r q)

theorem maxTo_spec (w : ℕ) (r : Slot) (x : get s p = .inr c) (y : get s q = .inr d) :
    ExecWithin w (maxTo r p q) s (put s r (max c d)) 3 := by
  have test := lt_eval (s := s) (a := saved 24 q) (b := saved 24 p) (x := d) (y := c) w y x
  by_cases lt : d < c
  · rw [max_eq_left lt.le]
    exact ⟨2,by decide,.branch_pos (n := 1) (test.trans (by simp [lt])) (moveTo_spec _ _ x)⟩
  rw [max_eq_right (le_of_not_gt lt)]
  exact ⟨3,le_rfl,.branch_neg (n := 1) (test.trans (by simp [lt])) (moveTo_spec _ _ y)⟩

end
end MatrixAlgorithms.Workspace
