import Algorithms.Matrix.Vector.Update

/-! Fill a word array with a constant from a protected register.
Both zero and out-of-range sentinels can be supplied at run time. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p x : ℕ} {s : D} {src : Reg}

def fillWord (src : Reg) : Block := update (.op (.copy 8 src))

theorem fillWord_spec (head : Bounds s n) (base : s.regs 4 = .inl p)
    (val : s.regs src = .inl x) (safe : Protected src)
    (fit : n < 2^w) (room : p+n ≤ 2^w) (small : x < 2^w) :
    ∃ t, Exec w (fillWord src) s t (n*6+3) ∧ Writes w (fillWord src) s p n ∧
      (∀ j : Fin n, t.mem (p+j.val) = .inl x) ∧ Keep s t ∧ Outside s t p n := by
  rw [show n*6+3 = 1+(n*(1+3+2)+2) by omega]
  apply updateCells_spec (z := fun _ => .inl x) (fun _ => decide_eq_true small)
    head base fit room rfl
  intro j d h
  exact ⟨_,exec_copy (dst := 8) ((h.keep src safe).trans val) small,rfl,h.idx,
    fun i hi => Function.update_of_ne (protected_ne hi).2.1 _ _,rfl⟩

end MatrixAlgorithms.Kernel
