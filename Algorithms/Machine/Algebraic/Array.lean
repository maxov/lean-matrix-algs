module

public import Algorithms.Machine.RAM.Access
public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured

/-!
# Access to algebraic RAM cells

The caller provides the mathematical contents of the cell. Frontier performs the address
checks and accounts for the temporary register in each indexed access.
-/

public section

namespace RAMLib.Algebraic

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w : ℕ} {s : Data (model K less) r} {addr dst src base index tmp : Fin r}
    {a i : ℕ} {x : K}

/-- Read a known value through a checked word address. -/
theorem exec_read {v : ℕ ⊕ K} (ha : s.regs addr = .inl a) (cell : s.mem a = v)
    (fit : a < 2 ^ w) (valid : admissible w v = true) :
    Exec (M := model K less) w (.op (.load dst addr)) s (s.set dst v) 1 := by
  subst v
  apply Exec.load (x := s) (a := a) (dst := dst) (addr := addr) (k := w)
  · change address w (s.regs addr) = some a
    simp [ha, address, fit]
  · exact valid

/-- Read an array of indices. Both the cell address and loaded word must fit. -/
theorem exec_loadWordAt {j : ℕ} (hb : s.regs base = .inl a) (hi : s.regs index = .inl i)
    (fit : a + i < 2 ^ w) (hj : j < 2 ^ w) (cell : s.mem (a + i) = .inl j) :
    Exec w (loadAt dst tmp base index) s
      ((s.set tmp (.inl (a + i))).set dst (.inl j)) 2 := by
  rw [← cell]
  exact exec_loadAt hb hi fit (by rw [cell]; exact decide_eq_true hj)

/-- Read a field element at an array index. The index and destination may coincide. -/
theorem exec_loadFieldAt (hb : s.regs base = .inl a) (hi : s.regs index = .inl i)
    (fit : a + i < 2 ^ w) (cell : s.mem (a + i) = .inr x) :
    Exec w (loadAt dst tmp base index) s
      ((s.set tmp (.inl (a + i))).set dst (.inr x)) 2 := by
  rw [← cell]
  exact exec_loadAt hb hi fit (by rw [cell]; rfl)

/-- Store an index, checking both the address sum and the word being written. -/
theorem exec_storeWordAt {j : ℕ} (hb : s.regs base = .inl a) (hi : s.regs index = .inl i)
    (fit : a + i < 2 ^ w) (ne : src ≠ tmp) (value : s.regs src = .inl j) (hj : j < 2^w) :
    Exec w (storeAt src tmp base index) s
      ((s.set tmp (.inl (a + i))).write (a + i) (.inl j)) 2 := by
  rw [← value]
  exact exec_storeAt hb hi fit ne (by rw [value]; exact decide_eq_true hj)

/-- Write a field element at an array index. The scratch register must spare the source. -/
theorem exec_storeFieldAt (hb : s.regs base = .inl a) (hi : s.regs index = .inl i)
    (fit : a + i < 2 ^ w) (ne : src ≠ tmp) (value : s.regs src = .inr x) :
    Exec w (storeAt src tmp base index) s
      ((s.set tmp (.inl (a + i))).write (a + i) (.inr x)) 2 := by
  rw [← value]
  exact exec_storeAt hb hi fit ne (by rw [value]; rfl)

theorem writesAt {s : Data (model K less) r} {src tmp base index : Fin r}
    {p i w : ℕ} {W : Set ℕ} (hb : s.regs base = .inl p) (hi : s.regs index = .inl i)
    (fit : p+i < 2^w) (ok : p+i ∈ W) :
    WritesIn w (storeAt src tmp base index) s W := by
  apply AtOps.seq (exec_wordAdd (dst := tmp) hb hi fit).within (WritesIn.read rfl)
  apply WritesIn.store (a := p+i) _ ok
  simp [model, Data.set, address, fit]

end RAMLib.Algebraic
