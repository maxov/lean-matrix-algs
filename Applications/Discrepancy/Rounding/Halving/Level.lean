import Applications.Discrepancy.Rounding.Halving.Inner

/-! Read one list length and dispatch the candidate loop, including
the empty lists at scales outside the comparison radius. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

def takeLevel : Prog :=
  .seq (.op (.load 5 4)) <| .seq (.op (.alu .wordAdd 4 ![4,1])) inner

theorem take_spec (h : Lane s B k v n p 0 0) (len : s.mem p = .inl l.length)
    (raw : OutputsSlice s.mem (p+1) (cells l)) (space : p+1+2*l.length < 2^w) :
    let f := passes B k v
    let u := used f l
    ∃ t, ExecWithin w takeLevel s t (2+testTime u) ∧
      Lane t B k v (if (l.find? f).isSome then 0 else n) (p+1+2*u) u 0 ∧ t.mem = s.mem := by
  let a := (s.set 5 (.inl l.length)).set 4 (.inl (p+1))
  have g : Lane a B k v n (p+1) 0 l.length :=
    ⟨⟨h.zero,h.one,h.index,h.unit,h.pot,h.scale,h.four⟩,h.levels,rfl,rfl,h.tried⟩
  obtain ⟨t,run,z,rest⟩ := inner_spec g raw space (by omega)
  rw [zero_add] at z
  dsimp only
  rw [show 2+testTime (used (passes B k v) l) = 1+(1+testTime (used (passes B k v) l)) by omega]
  exact ⟨_,(exec_read h.ptr len (by omega) (decide_eq_true (by omega : l.length < 2^w))).within.seq
    ((exec_wordAdd (u := p) (v := 1) (by exact h.ptr) (by exact h.one) (by omega)).within.seq run),
    z,rest⟩

def advance : Prog :=
  .branch (belowLength 0 3)
    (.seq (.op (.alu .wordSub 3 ![3,1])) <| .seq (.op (.alu .wordAdd 2 ![2,1])) <|
    .seq (.op (.alu .div 9 ![9,10])) (.op (.const 6 (.word 0)))) .skip

def loop : Prog := .loop (belowLength 0 3) (.seq takeLevel advance)

theorem success (w : ℕ) (h : Lane s B k v 0 p j 0) :
    ExecWithin w advance s s 5 ∧ Exec w loop s s 2 := by
  have done := (belowLength_eval (Nat.two_pow_pos w) le_rfl h.zero h.levels).trans
    (show some (decide (0 < (0:ℕ))) = some false by simp)
  have keep : Exec w advance s s 2 := .branch_neg (n := 0) done .skip
  exact ⟨keep.within.mono (by decide),.loop_exit done⟩

end
end MatrixDiscrepancy.StepCount.Halving
