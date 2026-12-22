module
public import Algorithms.Machine.Randomness.Online.Interval
public import Algorithms.Machine.Algebraic.Seek

/-! The interval is held in registers 10 and 11. A new random digit
arrives in 17. The integer denominator of a long prefix never occurs
in a machine word. -/
@[expose] public section
namespace RAMLib.Online.Weighted
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Flat Random
noncomputable section
variable {s : Source} {x : Data 24} {D : ℕ}

def endpoints : CPU 24 :=
  .seq (.op (.alu .wordAdd 11 ![17,1])) <| .seq (.op (.alu .toField 12 ![5])) <|
  .seq (.op (.alu .toField 10 ![17])) <| .seq (.op (.alu .toField 11 ![11])) <|
  .seq (.op (.alu .div 10 ![10,12])) (.op (.alu .div 11 ![11,12]))

theorem endpoints_spec (a : s.Digit) (one : x.regs 1 = .inl 1)
    (radix : x.regs 5 = .inl (2^s.bits)) (digit : x.regs 17 = .inl a.val) :
    ∃ y, GenericRAM.Exec s.width endpoints x y 6 ∧
      y.regs 10 = .inr (point a) ∧ y.regs 11 = .inr (edge a) := by
  have nz : (↑(2^s.bits:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have lo := a.isLt.trans s.fits
  have hi : a.val+1 < 2^s.width := lt_of_le_of_lt a.isLt s.fits
  rw [show edge a = (↑(a.val+1:ℕ):ℝ)/↑(2^s.bits:ℕ) by simp [edge]]
  exact ⟨_,thenDo 5 (exec_wordAdd digit one hi) <|
    thenDo 4 (exec_toField (by exact radix) s.fits) <|
    thenDo 3 (exec_toField (by exact digit) lo) <|
    thenDo 2 (exec_toField (i := a.val+1) rfl hi) <|
    thenDo 1 (exec_div (x := (a.val:ℝ)) rfl rfl nz)
      (exec_div (x := (↑(a.val+1:ℕ):ℝ)) rfl rfl nz),rfl,rfl⟩

def splitCell : CPU 24 :=
  .seq (.op (.alu .sub 14 ![11,10])) <| .seq (.op (.alu .sub 13 ![11,14])) <|
  .seq endpoints <|
  .seq (.op (.alu .mul 10 ![10,14])) <| .seq (.op (.alu .mul 11 ![11,14])) <|
  .seq (.op (.alu .add 10 ![13,10])) (.op (.alu .add 11 ![13,11]))

theorem split_spec (j : Fin D) (a : s.Digit) (one : x.regs 1 = .inl 1)
    (radix : x.regs 5 = .inl (2^s.bits)) (digit : x.regs 17 = .inl a.val)
    (low : x.regs 10 = .inr (point j)) (high : x.regs 11 = .inr (edge j)) :
    ∃ y, GenericRAM.Exec s.width splitCell x y 12 ∧
      y.regs 10 = .inr (point (extend j a)) ∧ y.regs 11 = .inr (edge (extend j a)) := by
  let w := edge j - point j
  let z := (x.set 14 (.inr w)).set 13 (.inr (edge j-w))
  obtain ⟨y,run,l,u⟩ := endpoints_spec (x := z) a one radix digit
  have frame := Frame.scratch run.within {10,11,12} (by decide)
  have span : y.regs 14 = .inr w := frame.reg 14 (by decide)
  have left : y.regs 13 = .inr (point j) :=
    (frame.reg 13 (by decide)).trans (congrArg Sum.inr (show edge j-w = point j by unfold w; ring))
  rw [extend_point,extend_edge]
  exact ⟨_,thenDo 11 (exec_sub high low) <|
    thenDo 10 (exec_sub (x := edge j) (y := w) (by exact high) rfl) <|
    thenDo 4 run <| thenDo 3 (exec_mul l span) <|
    thenDo 2 (exec_mul (x := edge a) (y := w) (by exact u) (by exact span)) <|
    thenDo 1 (exec_add (x := point j) (y := point a*w) (by exact left) rfl)
      (exec_add (x := point j) (y := edge a*w) (by exact left) rfl),rfl,rfl⟩

end
end RAMLib.Online.Weighted
