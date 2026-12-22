module
public import Algorithms.Machine.Algebraic.Width
public import Algorithms.Machine.Algebraic.Arithmetic

/-! A six-register machine can run a subroutine with an arbitrary
register file. Registers 0 and 1 hold the base addresses of the
spilled registers and the relocated memory. The remaining four
registers are scratch. Only the reserved interval can change. -/
@[expose] public section
namespace RAMLib.Algebraic.Spill
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
variable {r w v p : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) 6} {frame : ℕ → ℕ ⊕ K}

structure Holds (w v p : ℕ) (frame : ℕ → ℕ ⊕ K) (x : Data (model K less) r) (s : Data (model K less) 6) : Prop where
  room : p+r+2^w ≤ 2^v
  regs : s.regs 0 = .inl p
  memory : s.regs 1 = .inl (p+r)
  slots : ∀ i, s.mem (p+i.val) = x.regs i
  data : ∀ j, j < 2^w → s.mem (p+r+j) = x.mem j
  keep : ∀ j, j < p ∨ p+r+2^w ≤ j → s.mem j = frame j

namespace Holds
variable (h : Holds w v p frame x s)
include h

theorem wide : w ≤ v := by
  have := h.room
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

theorem scratch {i : Fin 6} (hi : 2 ≤ i.val) (a : ℕ ⊕ K) :
    Holds w v p frame x (s.set i a) := by
  refine ⟨h.room,?_,?_,h.slots,h.data,h.keep⟩
  · simpa [Data.set,show (0 : Fin 6) ≠ i by omega] using h.regs
  simpa [Data.set,show (1 : Fin 6) ≠ i by omega] using h.memory

theorem put (i : Fin r) (a : ℕ ⊕ K) :
    Holds w v p frame (x.set i a) (s.write (p+i.val) a) := by
  refine ⟨h.room,h.regs,h.memory,?_,?_,?_⟩
  · intro j
    by_cases eq : j = i
    · subst j
      simp [Data.set,Data.write]
    simp [Data.set,Data.write,h.slots,show j.val ≠ i.val from mt Fin.ext eq,eq]
  · intro j hj
    simp only [Data.write,Function.update_of_ne (by omega : p+r+j ≠ p+i.val)]
    exact h.data _ hj
  intro j hj
  have ne : j ≠ p+i.val := by
    rintro rfl
    exact hj.elim (Nat.not_lt.mpr (Nat.le_add_right ..))
      fun h => (Nat.add_lt_add_left i.isLt p).not_ge ((Nat.le_add_right ..).trans h)
  simp [Data.write,ne,h.keep _ hj]

theorem store {j : ℕ} (hj : j < 2^w) (a : ℕ ⊕ K) :
    Holds w v p frame (x.write j a) (s.write (p+r+j) a) := by
  refine ⟨h.room,h.regs,h.memory,?_,?_,?_⟩
  · intro i
    simp [Data.write,show p+i.val ≠ p+r+j by omega,h.slots]
  · intro i hi
    by_cases eq : i = j
    · subst i
      simp [Data.write]
    simp [Data.write,eq,h.data i hi]
  intro i hi
  simp [Data.write,show i ≠ p+r+j by omega,h.keep _ hi]

end Holds
end RAMLib.Algebraic.Spill
