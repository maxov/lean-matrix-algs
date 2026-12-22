import Algorithms.Matrix.Indexed.LevelRows

/-! Initialize an index array with the identity permutation. The same
row can seed a partition refinement or a stable partitioning pass. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Levels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {n w p : ℕ} {s : D}

theorem words_at {f : Fin n → Fin n} :
    OutputsSlice s.mem p (words f) ↔ Indices s p f := by
  constructor
  · intro h i
    simpa [words] using h i.val (by simp [words])
  intro h i hi
  simpa [words] using h ⟨i,by simpa [words] using hi⟩

theorem words_valid (f : Fin n → Fin n) (fit : n < 2^w) :
    ∀ x ∈ words f, admissible w x = true := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact decide_eq_true ((f i).isLt.trans fit)

def identity : Block := update (.op (.copy 8 3))

theorem identity_spec (head : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w) :
    ∃ t, ExecWithin w identity s t (n*6+3) ∧ OutputsSlice t.mem p (words (n := n) id) ∧
      Keep s t ∧ Outside s t p n := by
  obtain ⟨t,go,_,out,k,fr⟩ := updateCells_spec (element := .op (.copy 8 3)) (b := 1)
    (z := fun i : Fin n => .inl i.val) (fun i => by simp [admissible]; omega)
    head base fit room (by decide) (by
      intro j d h
      exact ⟨_,exec_copy (dst := 8) h.idx (j.isLt.trans fit),by simp [Data.set],h.idx,
        fun i hi => by simp [Data.set,(protected_ne hi).2.1],rfl⟩)
  exact ⟨t,go.within.mono (by omega),words_at.mpr out,k,fr⟩

end MatrixAlgorithms.Indexed.Levels
