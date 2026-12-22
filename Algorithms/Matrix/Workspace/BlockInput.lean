import Algorithms.Matrix.Workspace.Fit

/-! Read a contiguous block of arbitrary length across page boundaries. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def chunk (a : ℕ) (xs : Cells) (i : ℕ) := (xs.drop (i*a)).take a

theorem chunk_valid (ok : Record.Valid w l) (a i : ℕ) : Record.Valid w (chunk a l i) :=
  fun v hv => ok v (List.mem_of_mem_drop (List.mem_of_mem_take hv))

theorem pages_prefix {h h' : ℕ} {data : ℕ → Cells}
    (stored : OutputsSlice s.mem 64 (pages a h data)) (le : h' ≤ h) :
    OutputsSlice s.mem 64 (pages a h' data) := by
  intro i lt
  simp only [pages,List.length_ofFn] at lt
  have cell := stored i (by rw [pages,List.length_ofFn]; exact lt.trans_le (Nat.mul_le_mul_right a le))
  simpa only [pages,List.getElem_ofFn] using cell

theorem block_input {h : ℕ} {data : ℕ → Cells}
    (stored : OutputsSlice s.mem 64 (pages a h data))
    (layout : ∀ j, i.val ≤ j → j < h → data j = chunk a l (j-i.val))
    (pos : 0 < a) (room : i.val*a+l.length ≤ h*a) :
    OutputsSlice s.mem (base a i) l := by
  intro j lt
  have fit : i.val*a+j < h*a := by omega
  have div : (i.val*a+j)/a = i.val+j/a := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.add_comm]
  have mod : (i.val*a+j)%a = j%a := by rw [Nat.add_comm,Nat.add_mul_mod_self_right]
  have stop := (Nat.div_lt_iff_lt_mul pos).mpr fit
  rw [div] at stop
  have cell := stored (i.val*a+j) (by simpa [pages])
  simp only [pages,List.getElem_ofFn,div,mod,layout _ (Nat.le_add_right ..) stop,
    Nat.add_sub_cancel_left,chunk] at cell
  have eq := Nat.div_add_mod j a
  rw [Nat.mul_comm] at eq
  have bound : j%a < ((l.drop (j/a*a)).take a).length := by
    rw [List.length_take,List.length_drop]
    have := Nat.mod_lt j pos
    omega
  rw [List.getElem?_eq_getElem bound,List.getElem_take,List.getElem_drop] at cell
  simpa only [Option.getD_some,eq,base,Nat.add_assoc] using cell

end
end MatrixAlgorithms.Workspace
