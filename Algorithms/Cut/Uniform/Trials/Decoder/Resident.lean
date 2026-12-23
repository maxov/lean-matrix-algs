import Algorithms.Cut.Uniform.Trials.Decoder.Run
import Algorithms.Machine.Algebraic.Spill.Slice

/-! Decode a table already resident above the live game state.
The only scratch outside the table is the decoder's 38 register slots. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open RAMLib RAMLib.Algebraic RAMLib.Registers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w v p l : ℕ} {a : Fin 6 ↪ Fin l} {s : Data real l}

def resident (a : Fin 6 ↪ Fin l) (p n m r : ℕ) : Cslib.GenericRAM.Code real l :=
  rename a (Spill.runAt p (program n m r))

theorem resident_spec (x : Words.Buffer (count n r) (width r)) (hr : 0 < r)
    (fm : m < 2^w) (wide : 2^width r < 2^w) (endFit : count n r < 2^w)
    (room : p+38+2^w ≤ 2^v) (cells : ∀ i, s.mem (p+38+i.val) = .inl (x i).val) :
    ∃ t, ExecWithin v (resident a p n m r) s t (10*cost n m r+2) ∧
      OutputsSlice t.mem (p+38) (output r (read m r (layout n r x))) ∧
      (∀ j, j < p ∨ p+38+count n r ≤ j → t.mem j = s.mem j) ∧
      ∀ j, (∀ i, a i ≠ j) → t.regs j = s.regs j := by
  obtain ⟨y,run,_,out,fr⟩ := spec (Spill.state 38 p s.mem) x hr fm wide endFit cells
  obtain ⟨u,go,post⟩ := Spill.runAt_spec (s := view a s) room run.within
  let t := merge a s u
  refine ⟨t,?_,?_,?_,other a s u⟩
  · obtain ⟨j,hj,h⟩ := go
    exact ⟨j,hj,Registers.exec a h⟩
  · intro i hi
    have h := hi
    rw [length] at h
    exact (post.data i (h.trans endFit)).trans (by simpa only [zero_add] using out i hi)
  intro j hj
  by_cases h : j < p ∨ p+38+2^w ≤ j
  · exact post.keep j h
  have eq : j = p+38+(j-(p+38)) := by omega
  have last : j-(p+38) < 2^w := by omega
  have after : count n r ≤ j-(p+38) := by omega
  exact (show t.mem j = y.mem (j-(p+38)) by
    conv => lhs; rw [eq]
    exact post.data _ last).trans ((fr _ after).trans (by
      change s.mem (p+38+(j-(p+38))) = _
      rw [← eq]))

end UniformCut.Grid.Coordinates.Decoder
