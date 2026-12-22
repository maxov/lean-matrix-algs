import Algorithms.Matrix.Core.Copy
import Algorithms.Matrix.Workspace.Batch

/-! Copy a resident vector to any page, including itself. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def copyFrom (p q : Slot) (j : Page) : Program :=
  invokeWith [(1,33),(2,p),(4,slot j),(5,q)] (Kernel.copy 5)

theorem copyFrom_spec (h : Ready w a s) (len : get s p = .inl n)
    (src : get s q = .inl b) (data : ∀ i : Fin n, s.mem (b+i.val) = .inr (x i))
    (size : n < a) (room : b+n ≤ 2^w) (safe : b+n ≤ base a j ∨ base a j ≤ b) :
    ∃ t, ExecWithin w (copyFrom p q j) s t (4+(1+(n*7+2))) ∧
      Stored a t j x ∧ Changed a s t j := by
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.one,h.ptr,src] at setup
  obtain ⟨one,num,dest,atSrc,_⟩ := setup
  have := h.room j
  obtain ⟨t,run,_,out,_,fr⟩ := Kernel.copy_spec (z := fun i => Sum.inr (x i))
    ⟨one,num.trans len⟩ dest atSrc (by decide) (by omega : n < 2^w) (by omega) room safe
    (fun l => (congrFun mem _).trans (data l)) (fun _ => rfl)
  exact ⟨t,run.within,out,fr⟩

def duplicate (p : Slot) (i j : Page) := copyFrom p (slot i) j

theorem duplicate_spec (h : Ready w a s) (len : get s p = .inl n)
    (v : Stored a s i x) (j : Page) :
    ∃ t, ExecWithin w (duplicate p i j) s t (4+(1+(n*7+2))) ∧
      Stored a t j x ∧ Changed a s t j := by
  have := h.room i
  have := v.size
  apply copyFrom_spec h len (h.ptr i) v.data v.size (by omega)
  rcases lt_or_ge i j with lt|ge
  · exact .inl ((Nat.add_le_add_left this.le _).trans (apart a lt))
  exact .inr (Nat.add_le_add_left (Nat.mul_le_mul_right _ ge) _)

end
end MatrixAlgorithms.Workspace
