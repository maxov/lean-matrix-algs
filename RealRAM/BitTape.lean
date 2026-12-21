import RealRAM.RationalRAM
import BitComplexity.TapeDot
import Mathlib.Tactic.Ring

namespace RealRAM.Bit

/-- A tape is centered on the head. Negative indices are to its left. -/
abbrev Tape (α : Type) := ℤ → Option α

def tape {α : Type} (l : List α) : Tape α := fun i =>
  if 0 ≤ i then l[i.toNat]? else none

inductive Move where | left | stay | right
def offset : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

def tick {α : Type} (t : Tape α) (write : Option α) (move : Move) : Tape α :=
  fun i => if i + offset move = 0 then write else t (i + offset move)

variable {α : Type}
@[simp] theorem stay (t : Tape α) : tick t (t 0) .stay = t := by
  funext i
  simp [tick,offset]
  intro h
  rw [h]

theorem push (l : List α) (x : α) :
    tick (tick (tape l) (tape l 0) .left) (some x) .stay = tape (x::l) := by
  funext i
  simp only [tick,offset,tape,add_zero]
  by_cases e : i = 0
  · subst i; simp
  by_cases h : i < 0
  · simp [e,show i + -1 ≠ 0 by omega,show ¬ 0 ≤ i + -1 by omega,not_le.mpr h]
  rw [ite_eq_right e,ite_eq_left (show 0 ≤ i by omega),show i.toNat = (i + -1).toNat+1 by omega,List.getElem?_cons_succ]
  simp [show 0 ≤ i + -1 by omega]
  intro eq; simp [eq]

theorem pop (l : List α) (x : α) :
    tick (tape (x::l)) none .right = tape l := by
  funext i
  simp only [tick,offset,tape]
  by_cases h : i < 0
  · split <;> simp [show ¬ 0 ≤ i by omega]; omega
  rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
    show (i+1).toNat = i.toNat+1 by omega,List.getElem?_cons_succ]

end RealRAM.Bit
