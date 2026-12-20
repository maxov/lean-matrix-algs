import MatrixAlgorithms.Update

/-! A forward copy of tagged cells. The same code copies indices, field
entries and whole encoded objects, including their length headers. -/
namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n p q w : ℕ} {s t : D} {l r : Cells}

theorem joinSlices (left : OutputsSlice s.mem p l)
    (right : OutputsSlice s.mem (p+l.length) r) : OutputsSlice s.mem p (l ++ r) := by
  intro i hi
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]
    exact left i h
  · rw [List.getElem_append_right (by omega : l.length ≤ i)]
    rw [show p+i = p+l.length+(i-l.length) by omega]
    exact right _ _

theorem keepSlice (h : OutputsSlice s.mem p l)
    (eq : ∀ i < l.length, t.mem (p+i) = s.mem (p+i)) : OutputsSlice t.mem p l :=
  fun i hi => (eq i hi).trans (h i hi)

namespace Kernel

variable {src : Reg} {z : Fin n → ℕ ⊕ ℝ}

def copy (src : Reg) : Block := update (loadAt 8 10 src 3)

theorem copy_spec (head : Bounds s n) (dest : s.regs 4 = .inl p)
    (source : s.regs src = .inl q) (live : Protected src)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (cells : ∀ j : Fin n, s.mem (q+j.val) = z j) (valid : ∀ j, admissible w (z j) = true) :
    ∃ t, Exec w (copy src) s t (1 + (n * 7 + 2)) ∧
      Writes w (copy src) s p n ∧ (∀ j : Fin n, t.mem (p+j.val) = z j) ∧ Keep s t ∧ Outside s t p n := by
  apply updateCells_spec (b := 2) valid head dest fit hp rfl
  intro j d h
  have cell := (h.rest (q+j.val) (by omega)).trans (cells j)
  have read := exec_loadAt (dst := 8) (tmp := 10) ((h.keep src live).trans source) h.idx
    (by omega : q+j.val < 2^w) (by rw [cell]; exact valid j)
  rw [cell] at read
  refine ⟨_, read, rfl, h.idx, ?_, rfl⟩
  intro i hi
  obtain ⟨_, h8, _, h10, _⟩ := protected_ne hi
  simp [Data.set, h8, h10]

theorem copySlice (head : Bounds s n) (dest : s.regs 4 = .inl p)
    (source : s.regs src = .inl q) (live : Protected src)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (len : l.length = n) (cells : OutputsSlice s.mem q l)
    (valid : ∀ v ∈ l, admissible w v = true) :
    ∃ t, Exec w (copy src) s t (1 + (n * 7 + 2)) ∧
      OutputsSlice t.mem p l ∧ Keep s t ∧ Outside s t p n := by
  subst n
  obtain ⟨t, run, _, out, keep, frame⟩ := copy_spec (z := l.get) head dest source live fit hp hq safe
    (fun j => cells j j.isLt) (fun j => valid _ (List.get_mem ..))
  exact ⟨t, run, fun i hi => out ⟨i,hi⟩, keep, frame⟩

end Kernel
end
end MatrixAlgorithms
