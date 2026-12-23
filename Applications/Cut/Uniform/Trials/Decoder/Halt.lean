import Applications.Cut.Uniform.Trials.Decoder.Cost

/-! Pass the completed word buffer directly to the algebraic decoder. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {w n m r : ℕ}

theorem halt {t : Words.State} (hr : 0 < r) (fm : m < 2^w) (wide : 2^width r < 2^w)
    (room : count n r < 2^w) (pc : 16 ≤ w)
    (written : Words.Written 0 (count n r) (width r) (Words.start 0 (count n r) (width r)) t) :
    ExecutesSlice (M := real) w ((program n m r).program 0)
      ⟨0,Words.shared [] t⟩ (output r (read m r (layout n r (Words.words 0 (count n r) (width r) t))))
      (cost n m r + 1) := by
  let x := Words.words 0 (count n r) (width r) t
  obtain ⟨d,ex,ret,out,_⟩ := spec (n := n) (r := r) (Words.shared [] t) x hr fm wide room
    (fun i => by simpa only [zero_add] using
      Words.buffer_at (r := 38) (front := []) (by simp) written i)
  have code := (size n m r).trans_le (Nat.pow_le_pow_right (by decide) pc)
  have len : 0 + (output r (read m r (layout n r x))).length ≤ 2^w := by
    rw [zero_add,length]; exact room.le
  exact executesSlice_program ex 0 code ret (Nat.two_pow_pos w) len out (valid _)

end UniformCut.Grid.Coordinates.Decoder
