module
public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Order
public import Algorithms.Machine.Algebraic.Scan
public import Algorithms.Machine.Memory.Scratch

/-! Forward search for the first entry above a real threshold. A caller
can resume at a known lower bound on the answer. -/
@[expose] public section
namespace RAMLib.Algebraic.Linear
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {n w p lo i : ℕ} {s : Data real 24} {v : Fin n → ℝ} {x : ℝ}

def advance : Code real 24 :=
  .seq (loadAt 12 12 6 8)
    (.branch (.test .lt ![13,12]) (.op (.copy 9 8)) (.op (.alu .wordAdd 8 ![8,1])))

def seek : Code real 24 :=
  .seq (.op (.copy 9 2)) (.loop (belowLength 8 9) advance)

private theorem walk (one : s.regs 1 = .inl 1) (ptr : s.regs 6 = .inl p)
    (keys : ∀ j : Fin n, s.mem (p+j.val) = .inr (v j)) (target : s.regs 13 = .inr x)
    (left : s.regs 8 = .inl lo) (right : s.regs 9 = .inl n)
    (fit : p+n < 2^w) (top : i < n)
    (order : ∀ j : Fin n, x < v j ↔ i ≤ j.val)
    (gap : ℕ) (eq : lo+gap = i) :
    ∃ t, ExecWithin w (.loop (belowLength 8 9) advance) s t (7*gap+9) ∧ t.regs 8 = .inl i := by
  induction gap generalizing s lo
  all_goals
    have test := (wordLt_eval (by omega : lo < 2^w) (by omega : n < 2^w) left right).trans
      (by simp [show lo < n by omega] : _ = some true)
    let j : Fin n := ⟨lo,by omega⟩
    let d := s.set 12 (.inr (v j))
    have get : Exec w (loadAt 12 12 6 8) s d 2 := by
      simpa [d,Data.set] using exec_loadFieldAt (dst := 12) (tmp := 12) ptr left
        (by omega : p+lo < 2^w) (keys j)
    have cmp := lt_eval (s := d) (a := 13) (b := 12) (x := x) (y := v j) w target rfl
    have lt : x < v j ↔ i ≤ lo := order j
  case zero =>
    have c := exec_copy (s := d) (dst := 9) (a := 8) (n := lo) left (by omega : lo < 2^w)
    have step : ExecWithin w advance s (d.set 9 (.inl lo)) 5 :=
      get.within.seq (.branch_pos (cmp.trans (by simp [lt,show i ≤ lo by omega])) (c.within.mono (by decide : 1 ≤ 2)))
    have stop := wordLt_eval (s := d.set 9 (.inl lo)) (idx := 8) (len := 9)
      (by omega : lo < 2^w) (by omega : lo < 2^w) left rfl
    rw [show 7*0+9 = 5+2+2 by decide,← eq,Nat.add_zero]
    exact ⟨_,.loop_iter test step (.loop_exit (stop.trans (by simp))),left⟩
  case succ b ih =>
    have inc := exec_wordAdd (x := d) (a := 8) (b := 1) (dst := 8) (u := lo) (v := 1)
      left one (by omega : lo+1 < 2^w)
    let e := d.set 8 (.inl (lo+1))
    have step : ExecWithin w advance s e 5 :=
      get.within.seq (.branch_neg (cmp.trans (by simp [lt,show ¬ i ≤ lo by omega]))
        inc.within)
    obtain ⟨t,tail,endpos⟩ := ih (s := e) (lo := lo+1) one ptr keys target rfl right (by omega)
    rw [show 7*(b+1)+9 = 5+(7*b+9)+2 by omega]
    exact ⟨_,.loop_iter test step tail,endpos⟩

theorem seek_spec (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl n) (ptr : s.regs 6 = .inl p) (keys : ∀ j : Fin n, s.mem (p+j.val) = .inr (v j))
    (target : s.regs 13 = .inr x) (left : s.regs 8 = .inl lo) (fit : p+n < 2^w)
    (le : lo ≤ i) (top : i < n) (order : ∀ j : Fin n, x < v j ↔ i ≤ j.val) :
    ∃ t, ExecWithin w seek s t (7*(i-lo)+10) ∧ t.regs 8 = .inl i ∧
      Frame {8,9,12} ∅ s t := by
  have c := exec_copy (dst := 9) len (by omega : n < 2^w)
  obtain ⟨t,loop,out⟩ := walk (s := s.set 9 (.inl n)) one ptr keys target left rfl
    fit top order (i-lo) (Nat.add_sub_of_le le)
  have run : ExecWithin w seek s t (7*(i-lo)+10) := by
    rw [show 7*(i-lo)+10 = 1+(7*(i-lo)+9) by omega]
    exact c.within.seq loop
  exact ⟨_,run,out,Frame.scratch run _ (by decide)⟩

end
end RAMLib.Algebraic.Linear
