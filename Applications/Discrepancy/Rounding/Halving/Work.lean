import Applications.Discrepancy.Rounding.Halving.Init

/-! Return the level and position as two words. Time depends on
the inspected prefix, word width also covers the budget and suffix. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

def emit : Prog := .seq (.op (.store 0 2)) (.op (.store 1 6))

theorem emit_spec {z : ℕ × ℕ} (h : Found s w z) (fit : 1 < 2^w) :
    ∃ t, Exec w emit s t 2 ∧ slice 0 output w z t := by
  have left := Exec.store (k := w) (x := s) (addr := 0) (src := 2) (a := 0)
    (by simp [address,h.zero]) (by simp [admissible,h.level,h.levelFit])
  rw [h.level] at left
  let a := s.write 0 (.inl z.1)
  have right := Exec.store (k := w) (x := a) (addr := 1) (src := 6) (a := 1)
    (by simp [address,a,Data.write,h.one,fit]) (by simp [admissible,a,Data.write,h.slot,h.slotFit])
  rw [show a.regs 6 = .inl z.2 from h.slot] at right
  refine ⟨_,left.seq right,0,h.zero,Nat.two_pow_pos w,?_,?_,?_⟩
  · simp [output]; omega
  · simp [output,outputsSlice_cons,Data.write,a]
    exact fun _ h => False.elim (by simp at h)
  · simp [output,admissible,h.levelFit,h.slotFit]

def program : Prog := .seq init (.seq loop emit)
def report (a : Request) := scan a.1 a.2.1 2 a.2.2
def start : Rep Q 16 Request := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode a) ∧
  a.1 < 2^w ∧ 3+(rows a.2.2).length < 2^w

theorem realizes : Realizes program start (slice 0 output) (fun a => (report a).answer)
    (fun a => 18+(loopTime (report a)+2)) (fun _ _ => True) := by
  rintro w ⟨B,v,ls⟩ s ⟨zero,raw,hb,room⟩
  change 3+(rows ls).length < 2^w at room
  obtain ⟨a,setup,h,cells⟩ := init_spec (ls := ls) zero raw hb room
  have := length_le ls
  obtain ⟨b,go,g⟩ := loop_spec h cells room (by omega)
  obtain ⟨t,ret,out⟩ := emit_spec g (by omega)
  exact ⟨_,setup.within.seq (go.seq ret.within),out,trivial⟩

def time (r : Report) := 23+11*r.levels+15*r.tests
def extent (a : Request) := a.1+3+(rows a.2.2).length

theorem pc : program.size < 2^7 := by decide

theorem space {a : Request} (hw : Cslib.WordRAM.logWidth 7 (extent a) ≤ w) :
    start w a (State.initList (M := Q) (.inl 0) (input.encode a)).data := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (extent a)
  have le := h.trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans hw))
  unfold extent at le
  exact ⟨rfl,State.outputsSlice_initList _ _ rfl,by omega,by omega⟩

theorem execute (a : Request) (hw : Cslib.WordRAM.logWidth 7 (extent a) ≤ w) :
    ∃ t, ExecutesSlice w (program.program 0) (.initList (.inl 0) (input.encode a))
      (output.encode (report a).answer) t ∧ t ≤ time (report a) := by
  rw [show time (report a) = 18+(loopTime (report a)+2)+1 by unfold time loopTime; omega]
  exact realizes.executesSlice (space hw)
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

theorem prefix_work : UniformComputableInO input output (fun a => (report a).answer)
    (fun a => (report a).levels+(report a).tests) (·+1)
    (fun a w => Cslib.WordRAM.logWidth 7 (extent a) ≤ w) := by
  apply realizes.workAt pc (by decide : 0 < 23)
  · exact fun _ _ hw _ => space hw
  · intro a; unfold loopTime; omega

theorem search_work : UniformComputableInOLogWord input output (fun a => (report a).answer)
    extent (·+1) := by
  apply realizes.work (by decide) pc (by decide : 0 < 15)
  · exact fun _ _ hw _ => space hw
  · rintro ⟨B,v,ls⟩
    have h := budget_le B 2 v ls
    dsimp only [extent,report,loopTime] at *
    omega

end
end MatrixDiscrepancy.StepCount.Halving
