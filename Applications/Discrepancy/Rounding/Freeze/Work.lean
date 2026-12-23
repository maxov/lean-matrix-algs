import Applications.Discrepancy.Rounding.Freeze.Start

/-! Return a zero-based position and a rational sign. The bound
includes the unsuccessful guard on an empty vector. -/
namespace MatrixDiscrepancy.Algorithm.Near
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Gaussian.Exact.RAM (Q X Prog)
open Motion (dt)
noncomputable section

variable {n d r i k w : ℕ} {x : ℚ} {l : List ℚ} {s a t : X}

def emit : Prog :=
  .seq (.op (.store 0 3)) (.op (.store 8 4))

theorem emit_spec (h : Answer s w i x) (fit : 1 < 2^w) :
    ∃ t, Exec w emit s t 2 ∧ slice 0 output w (i,x) t := by
  have left := Exec.store (k := w) (x := s) (addr := 0) (src := 3) (a := 0)
    (by simp [address,h.zero]) (by simp [admissible,h.idx,h.fit])
  rw [h.idx] at left
  let a := s.write 0 (.inl i)
  have right := Exec.store (k := w) (x := a) (addr := 8) (src := 4) (a := 1)
    (by simp [address,a,Data.write,h.one,fit]) (by simp [admissible,a,Data.write,h.sign])
  rw [show a.regs 4 = .inr x from h.sign] at right
  refine ⟨_,left.seq right,0,h.zero,Nat.two_pow_pos w,(by change 0+2 ≤ 2^w; omega),?_,?_⟩
  · simp [output,Rational.scalar,outputsSlice_cons,Data.write,a]
    exact fun _ h => False.elim (by simp at h)
  · simp [output,Rational.scalar,admissible,h.fit]

def program : Prog := .seq beginScan (.seq loop emit)
def start : Rep Q 48 (ℕ × List ℚ) := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode a) ∧
  a.1 < 2^w ∧ 2+a.2.length < 2^w

def budget (k : ℕ) (l : List ℚ) := (9+(Motion.growTime k+4))+(loopTime k l+2)

theorem realizes : Realizes program start (slice 0 output) (fun a => find a.1 a.2)
    (fun a => budget a.1 a.2) (fun _ _ => True) := by
  rintro w ⟨k,l⟩ s ⟨zero,raw,fit,room⟩
  change 2+l.length < 2^w at room
  obtain ⟨a,setup,h,data⟩ := begin_spec zero raw fit room
  obtain ⟨b,go,z⟩ := loop_spec h data (Nat.zero_add _) room
  rw [Nat.zero_add] at z
  obtain ⟨t,ret,out⟩ := emit_spec z (by omega)
  exact ⟨_,setup.within.seq (go.seq ret.within),out,trivial⟩

theorem time (k : ℕ) (l : List ℚ) :
    budget k l+1 = 22+4*k+13*inspected k l := by
  unfold budget Motion.growTime loopTime
  ring

theorem pc : program.size < 2^7 := by decide

def extent (a : ℕ × List ℚ) := a.1+2+a.2.length

theorem space {a : ℕ × List ℚ} (hw : Cslib.WordRAM.logWidth 7 (extent a) ≤ w) :
    start w a (State.initList (M := Q) (.inl 0) (input.encode a)).data := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (extent a)
  have le := h.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans hw))
  unfold extent at le
  exact ⟨rfl,State.outputsSlice_initList _ _ rfl,by omega,by omega⟩

theorem execute (k : ℕ) (l : List ℚ) (hw : Cslib.WordRAM.logWidth 7 (extent (k,l)) ≤ w) :
    ∃ t, ExecutesSlice w (program.program 0) (.initList (.inl 0) (input.encode (k,l)))
      (output.encode (find k l)) t ∧ t ≤ 22+4*k+13*inspected k l := by
  rw [← time]
  exact realizes.executesSlice (space hw)
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

theorem find_work : UniformComputableInOLogWord input output (fun a => find a.1 a.2)
    extent (·+1) := by
  apply realizes.work (by decide) pc (by decide : 0 < 13)
  · exact fun _ _ hw _ => space hw
  · intro a
    rw [time]; unfold extent
    have := inspected_le a.1 a.2
    omega

end
end MatrixDiscrepancy.Algorithm.Near
