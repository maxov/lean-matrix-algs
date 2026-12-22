import Algorithms.Matrix.Indexed.SparseCopy

/-! Invert a stream of distinct keys into a sparse index table.
The loop counter supplies each value directly. No auxiliary array
of consecutive indices is needed. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.SparseCopy
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} {n p j w : ℕ} {s : D} {e : V ≃ Fin n}
    {xs : List V} {rank : V → ℕ}

def nextRank : Block :=
  .seq (.op (.copy 23 6)) (.op (.alu .wordAdd 6 ![6,1]))

def ranks : Block := writeFrom nextRank

theorem ranks_spec (atKey : ∀ i x, xs[i]? = some x → rank x = i)
    (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1) (zero : s.regs 6 = .inl 0)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (gap : p+n ≤ j ∨ j+xs.length ≤ p) (cap : p+n ≤ 2^w) (room : j+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs)) :
    ∃ t, ExecWithin w ranks s t (xs.length*8+2) ∧ t.regs 6 = .inl xs.length ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = .inl (rank x)) ∧
      Frame (M := real) {3,4,6,21,23} (targets e p xs) s t := by
  let I (ys : List V) (d : D) := d.regs 6 = .inl ys.length
  obtain ⟨t,go,out,last,fr⟩ := writeFrom_spec (read := nextRank) (b := 2)
    (R := {6,23}) (f := fun v => .inl (rank v)) I zero (by decide)
    (fun _ _ _ h k _ => (k 6 (by decide)).trans h) (by
      rintro x ys d ⟨zs,eq⟩ h unit _
      have split : xs = ys.reverse ++ x :: zs.reverse := by
        simpa using congrArg List.reverse eq.symm
      have len : xs.length = ys.length+(zs.length+1) := by
        simpa using congrArg List.length split
      have key : rank x = ys.length := atKey _ _ (by
        rw [split,List.getElem?_append_right (by simp)]
        simp)
      have copy := exec_copy (dst := 23) (show d.regs 6 = .inl ys.length from h)
        (by omega : ys.length < 2^w)
      have inc := exec_wordAdd (x := d.set 23 (.inl ys.length)) (a := 6) (b := 1) (dst := 6)
        (u := ys.length) (v := 1) h unit (by omega : ys.length+1 < 2^w)
      have step : ExecWithin w nextRank d _ 2 := (copy.seq inc).within
      exact ⟨_,step,congrArg Sum.inl key.symm,rfl,Frame.scratch step _ (by decide)⟩) (by
      intro x hx
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
      rw [atKey i x (by rw [List.getElem?_eq_getElem hi,eq])]
      exact decide_eq_true (by omega : i < 2^w))
    base one start stop gap cap room src
  unfold I at last
  rw [List.length_reverse] at last
  exact ⟨t,go,last,out,fr.mono (by intro x; simp; tauto) le_rfl⟩

end MatrixAlgorithms.Indexed.SparseCopy
