import Applications.Discrepancy.Rounding.Motion.Start

/-! Through-halt cost for both output coordinates. Only k affects
the address width, and the magnitude of r affects the search time. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open Gaussian.Exact.RAM (Q X Prog Pair finish finish_spec output)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ} {a : Velocity}
variable {s t : X}

def program : Prog := .seq setup (.seq update finish)
def budget (a : Velocity) := (9+(growTime a.k+4))+(updateTime a+4)

def start : Rep Q 48 Velocity := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode a) ∧ 4 < 2^w ∧ a.k < 2^w

theorem realizes : Realizes program start (slice 0 output) move budget (fun _ _ => True) := by
  rintro w a s ⟨zero,raw,fit,idx⟩
  obtain ⟨d,go,g⟩ := setup_spec zero raw fit idx
  obtain ⟨e,run,val⟩ := update_spec w g
  obtain ⟨t,put,out⟩ := finish_spec val (by omega : 2 < 2^w)
  exact ⟨_,go.within.seq (run.seq put.within),out,trivial⟩

theorem charged (a : Velocity) : budget a+1 ≤ 96+4*a.k+44*height a := by
  unfold budget growTime updateTime snapTime IntegerSearch.floorCost
  have := log_bound a
  omega

theorem pc : program.size < 2^8 := by decide

theorem space (hw : Cslib.WordRAM.logWidth 8 a.k ≤ w) :
    start w a (State.initList (M := Q) (.inl 0) (input.encode a)).data := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)
  exact ⟨rfl,State.outputsSlice_initList _ _ rfl,by omega,
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a.k).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans hw))⟩

theorem move_work : UniformComputableInOLogWord input output move height (·+1) := by
  apply realizes.work (by decide) pc (by decide : 0 < 96)
  · intro a w hw _
    exact space ((Cslib.WordRAM.logWidth_mono le_rfl
      (show a.k ≤ height a by unfold height; omega)).trans hw)
  · intro a
    exact (charged a).trans (by unfold height; omega)

theorem execute (a : Velocity) (hw : Cslib.WordRAM.logWidth 8 a.k ≤ w) :
    ∃ t, ExecutesSlice w (program.program 0) (.initList (.inl 0) (input.encode a))
      (output.encode (move a)) t ∧ t ≤ 96+4*a.k+44*height a := by
  obtain ⟨t,run,ht⟩ := realizes.executesSlice (space hw)
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))
  exact ⟨_,run,ht.trans (charged a)⟩

end
end MatrixDiscrepancy.Algorithm.Motion
