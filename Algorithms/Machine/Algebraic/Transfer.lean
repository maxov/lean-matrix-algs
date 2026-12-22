module

public import Algorithms.Machine.Algebraic.Tabulate

/-! Forward copy of arbitrary admissible cells. Overlap is harmless
when the destination starts at or below the source. -/
@[expose] public section
namespace RAMLib.Algebraic.Tabulate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {r n p q w : ℕ} {s : Data (model K less) r} {z : Fin n → ℕ ⊕ K} {src : Fin r}

def copy (u : Tabulate r) (src : Fin r) : Code (model K less) r :=
  u.program (loadAt u.val u.tmp src u.idx)

theorem copy_spec (u : Tabulate r) (P : Fin r → Prop)
    (spare : ∀ j, P j → j ≠ u.idx ∧ j ≠ u.tmp ∧ j ≠ u.val)
    (fixed : P u.one ∧ P u.len ∧ P u.dst) (live : P src) (ne : u.idx ≠ u.val)
    (one : s.regs u.one = .inl 1) (len : s.regs u.len = .inl n)
    (dest : s.regs u.dst = .inl p) (source : s.regs src = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (cells : ∀ j : Fin n, s.mem (q+j.val) = z j) (valid : ∀ j, admissible w (z j) = true) :
    ∃ t, Exec w (u.copy src) s t (1+(n*7+2)) ∧
      WritesIn w (u.copy src) s (Set.Ico p (p+n)) ∧ (∀ j : Fin n, t.mem (p+j.val) = z j) ∧
      (∀ i, P i → t.regs i = s.regs i) ∧ (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  apply u.spec P (b := 2) (fun i h => ⟨(spare i h).1,(spare i h).2.1⟩)
    fixed valid one len dest fit hp rfl
  intro j d h
  have cell := (h.rest (q+j.val) (by omega)).trans (cells j)
  have read := exec_loadAt (dst := u.val) (tmp := u.tmp) ((h.keep src live).trans source) h.idx
    (by omega : q+j.val < 2^w) (by rw [cell]; exact valid j)
  rw [cell] at read
  refine ⟨_,read,by simp [Data.set],by simp [Data.set,ne,u.separate,h.idx],?_,rfl⟩
  intro i hi
  simp [Data.set,(spare i hi).2.1,(spare i hi).2.2]

end RAMLib.Algebraic.Tabulate
