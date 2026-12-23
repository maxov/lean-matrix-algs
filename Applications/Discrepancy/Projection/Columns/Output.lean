import Applications.Discrepancy.Projection.Columns.Normalize

/-! Return the number of tests, a flag and a length-prefixed vector.
On success the one-based index equals the number of tests. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def buffer : Backfill 48 := ⟨41,25,43,44,46,by decide⟩
def write : Prog := .seq (buffer.prepend 46) (.seq (buffer.prepend 44) (buffer.prepend 43))

abbrev encoding : ValueEncoding Q (ℕ × Bool × List ℚ) := encProd encWord (encProd encBool Rational.vector)
def pack (k : ℕ) (z : Answer d) := (k,z.isSome,List.ofFn (coords z))

variable {z : Answer d}

theorem write_spec (one : s.regs 25 = .inl 1) (ptr : s.regs 41 = .inl (b+3))
    (count : s.regs 43 = .inl k) (bit : s.regs 44 = .inl z.isSome.toNat)
    (len : s.regs 46 = .inl (length z)) (data : ArrayAt s w (b+3) (coords z))
    (hk : k < 2^w) :
    ∃ t, Exec w write s t 6 ∧ slice 41 encoding w (pack k z) t := by
  have room := data.fit
  have ok : z.isSome.toNat < 2^w := by
    cases z
    · exact Nat.two_pow_pos w
    · exact (by omega : 1 < 2^w)
  have n := buffer.prepend_spec (src := 46) (p := b+2) (by decide) ptr one len
    (by omega : b+3 < 2^w) (by omega)
  let x := (s.set 41 (.inl (b+2))).write (b+2) (.inl (length z))
  have f := buffer.prepend_spec (s := x) (src := 44) (p := b+1) (by decide) rfl
    (by exact one) (by exact bit) (by omega) ok
  let y := (x.set 41 (.inl (b+1))).write (b+1) (.inl z.isSome.toNat)
  have m := buffer.prepend_spec (s := y) (src := 43) (p := b) (by decide) rfl
    (by exact one) (by exact count) (by omega) hk
  let t := (y.set 41 (.inl b)).write b (.inl k)
  refine ⟨t,n.seq (f.seq m),b,rfl,by omega,?_,?_,?_⟩
  all_goals simp only [encoding,pack,encProd_encode,encWord_encode,encBool_encode,
    List.singleton_append,vectorCells]
  · simp only [List.length_cons,List.length_ofFn]; omega
  · rw [outputsSlice_cons,outputsSlice_cons,outputsSlice_cons]
    refine ⟨by simp [t,Data.write],by simp [t,y,Data.write,Data.set],
      by simp [t,x,y,Data.write,Data.set,show b+2 ≠ b by omega],?_⟩
    intro i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn]
    simpa [t,y,x,Data.set,Data.write,show b+3+i ≠ b by omega,
      show b+3+i ≠ b+1 by omega,show b+3+i ≠ b+2 by omega] using data.cell ⟨i,hi⟩
  · intro val hv
    simp only [List.mem_cons,List.mem_ofFn] at hv
    rcases hv with rfl | rfl | rfl | ⟨i,rfl⟩
    · exact decide_eq_true hk
    · exact decide_eq_true ok
    · exact decide_eq_true (by omega : length z < 2^w)
    · rfl

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
