module

public import Algorithms.Machine.Algebraic.Scan
public import Mathlib.Order.Interval.Set.Basic

/-! Reserve a contiguous block of scratch cells and initialize every cell.
The cursor and the temporary limit both point at the next free address on return. -/

@[expose] public section

namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool} {r : ℕ}

/-- The caller supplies the value (a word or field element) and the increment one.
Length is dead after the first instruction, so it may double as the limit. -/
def alloc (ptr len limit one value : Fin r) : Code (model K less) r :=
  .seq (.op (.alu .wordAdd limit ![ptr, len])) <|
    .loop (belowLength ptr limit) <|
      .seq (.op (.store ptr value)) (.op (.alu .wordAdd ptr ![ptr, one]))

/-- No initial contents are required, even for reuse of dirty scratch. The
one-past-the-end pointer must fit. Initialization costs four steps per cell. -/
theorem alloc_spec {s : Data (model K less) r} {w base n : ℕ} {v : ℕ ⊕ K}
    {ptr len limit one value : Fin r}
    (p : s.regs ptr = .inl base) (l : s.regs len = .inl n)
    (inc : s.regs one = .inl 1) (val : s.regs value = v)
    (fit : base + n < 2^w) (valid : admissible w v = true)
    (distinct : ptr ≠ limit) (ho : one ∉ ({ptr, limit} : Set (Fin r)))
    (hv : value ∉ ({ptr, limit} : Set (Fin r))) :
    ∃ t, Exec w (alloc ptr len limit one value) s t (4*n+3) ∧
      WritesIn w (alloc ptr len limit one value) s (Set.Ico (α := ℕ) base (base+n)) ∧
      t.regs ptr = .inl (base+n) ∧ t.regs limit = .inl (base+n) ∧
      (∀ i < n, t.mem (base+i) = v) ∧ Frame {ptr,limit} (Set.Ico (α := ℕ) base (base+n)) s t := by
  let I (i : ℕ) (d : Data (model K less) r) :=
    d.regs ptr = .inl (base+i) ∧ d.regs limit = .inl (base+n) ∧
    (∀ j < i, d.mem (base+j) = v) ∧ Frame {ptr,limit} (Set.Ico (α := ℕ) base (base+n)) s d
  have start := exec_wordAdd (dst := limit) p l fit
  have init : I 0 (s.set limit (.inl (base+n))) := by
    refine ⟨by simp [Data.set, distinct, p], by simp [Data.set], by simp, ?_⟩
    exact (Frame.set ..).mono (by simp) (by simp)
  let body : Code (model K less) r :=
    .seq (.op (.store ptr value)) (.op (.alu .wordAdd ptr ![ptr, one]))
  have step (i : ℕ) (d : Data (model K less) r) (h : I i d) (hi : i < n) :
      ∃ e, Exec w body d e 2 ∧ I (i+1) e := by
    obtain ⟨cur, stop, written, frame⟩ := h
    have data := (frame.reg value hv).trans val
    have store := Exec.store (k := w) (x := d) (addr := ptr) (src := value) (a := base+i)
      (by simp [model, address, cur, show base+i < 2^w by omega])
      (by rw [data]; exact valid)
    have advance := exec_wordAdd (x := d.write (base+i) (d.regs value)) (dst := ptr)
      (a := ptr) (b := one) (u := base+i) (v := 1) cur ((frame.reg one ho).trans inc)
      (by omega : base+i+1 < 2^w)
    refine ⟨_, store.seq advance, ?_, ?_, ?_, ?_⟩
    · simp [Data.set, Nat.add_assoc]
    · simp [Data.set, Data.write, distinct.symm, stop]
    · intro j hj
      by_cases eq : j = i
      · simp [Data.set, Data.write, eq, data]
      · simp [Data.set, Data.write, Function.update_of_ne (by omega : base+j ≠ base+i),
          written j (by omega)]
    · exact (frame.trans ((Frame.write ..).mono (by simp)
        (by simp [Set.mem_Ico]; omega))).trans ((Frame.set ..).mono (by simp) (by simp))
  obtain ⟨t, run, out⟩ := scanFromExact (body := body) (b := 2) ptr limit fit (Nat.le_add_right base n)
    (fun j d => base ≤ j ∧ I (j-base) d)
    (by
      rintro i d ⟨le, h⟩
      exact ⟨by rw [h.1, Nat.add_sub_of_le le], h.2.1⟩)
    ⟨le_rfl, by simpa using init⟩ (by
      rintro i d ⟨le,h⟩ hi
      obtain ⟨e, he, h'⟩ := step (i-base) d h (by omega)
      exact ⟨e, he, by omega, by rw [show i+1-base = i-base+1 by omega]; exact h'⟩)
  refine ⟨t, by rw [show 4*n+3 = 1+((base+n-base)*(2+2)+2) by omega]; exact start.seq run, ?_, by simpa [I] using out.2⟩
  apply AtOps.seq start.within (WritesIn.read rfl)
  apply AtOps.loop (fun i d => i ≤ n ∧ I i d) (a := 0) ⟨Nat.zero_le _,init⟩
  rintro i d ⟨le,h⟩ test
  have lt : i < n := by
    simpa [belowLength_eval fit (Nat.add_le_add_left le base) h.1 h.2.1] using test
  obtain ⟨e,he,next⟩ := step i d h lt
  refine ⟨?_,i+1,e,2,he.within,lt,next⟩
  rw [AtOps]
  refine ⟨WritesIn.store (a := base+i) ?_ ?_,fun _ _ _ => WritesIn.read rfl⟩
  · simp [model,address,h.1,show base+i < 2^w by omega]
  · simp [lt]

end RAMLib.Algebraic
