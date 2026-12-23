import Applications.Cut.Nonuniform.Mesh.Layout
import Applications.Cut.Nonuniform.Reduction.Theory.Weight
import Algorithms.Numerics.Denominator.Work

/-! The rational scale factor and the four-adic square decomposition
both need the product of absolute numerator and denominator. Recover it
from the scalar, even when its reduced components exceed the word range. -/
namespace SC.WeightRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open SC.MeshRAM (slots)

variable {w : ℕ} {s a : Scores.State} {q : ℚ}

def product (q : ℚ) := q.num.natAbs * q.den

def loadArg : Block :=
  .seq (.op (.const 20 (.rational 0))) (.op (.alu .add 20 ![12,20]))

def parts : Block :=
  .seq loadArg <| .seq (Denominator.program slots 27) <|
  .seq (.op (.alu .mul 20 ![12,27])) <| .seq (.op (.alu .mul 20 ![20,27]))
    (Denominator.magnitude slots)

def partCost (q : ℚ) := 2+(Denominator.cost q+(1+(1+3)))

theorem parts_spec (w : ℕ) (arg : s.regs 12 = .inr q) :
    ∃ a, ExecWithin w parts s a (partCost q) ∧ a.regs 20 = .inr (product q : ℚ) ∧
      a.regs 27 = .inr (q.den : ℚ) ∧ Frame {20,21,22,23,24,25,26,27} ∅ s a := by
  have get : ∃ a, Exec w loadArg s a 2 ∧ a.regs 12 = .inr q ∧ a.regs 20 = .inr q := by
    refine ⟨_,thenDo 1 exec_zero (exec_add (x := q) (y := 0) (by exact arg) rfl),
      arg,by simp [Data.set]⟩
  obtain ⟨a,load,qa,x⟩ := get
  obtain ⟨b,run,den⟩ := Denominator.program_spec (u := slots) (acc := 27)
    (s := a) (x := q) w x (by decide)
  have fr := Frame.scratch run {20,21,22,23,24,25,26,27} (by decide)
  have mul := exec_mul (w := w) (dst := 20) ((fr.reg 12 (by decide)).trans qa) den
  let c := b.set 20 (.inr (q*q.den))
  have last := exec_mul (w := w) (s := c) (dst := 20) (a := 20) (b := 27)
    (x := q*q.den) (y := q.den) rfl den
  obtain ⟨d,mag,out⟩ := Denominator.magnitude_spec (u := slots) (x := q*q.den*q.den)
    (s := c.set 20 (.inr (q*q.den*q.den))) w rfl
  have keep := Frame.scratch mag.within {20,22} (by decide)
  have prog : ExecWithin w parts s d (partCost q) :=
    load.within.seq (run.seq (mul.seq (last.seq mag)).within)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℚ) ≤ q.den),
    Denominator.num_eq,← Nat.cast_mul] at out
  exact ⟨d,prog,out,(keep.reg 27 (by decide)).trans den,Frame.scratch prog _ (by decide)⟩

def weight : Block :=
  .seq parts <| .seq (IntegerSearch.sqrt slots) (.op (.alu .div 23 ![23,27]))

def cost (q : ℚ) := partCost q+(IntegerSearch.sqrtCost (product q)+1)

theorem weight_spec (w : ℕ) (arg : s.regs 12 = .inr q) :
    ∃ a, ExecWithin w weight s a (cost q) ∧ a.regs 23 = .inr (scaleWeight q) ∧
      Frame {20,21,22,23,24,25,26,27} ∅ s a := by
  obtain ⟨a,get,x,den,_⟩ := parts_spec w arg
  obtain ⟨b,root,out⟩ := IntegerSearch.sqrt_spec (s := a) (u := slots) (n := product q) w x
  have fr := IntegerSearch.sqrt_frame root.within
  have div := exec_div (w := w) (dst := 23) out ((fr.reg 27 (by decide)).trans den)
    (Nat.cast_ne_zero.mpr q.den_ne_zero)
  have run := get.seq (root.seq div).within
  exact ⟨_,run,rfl,Frame.scratch (p := weight) run _ (by decide)⟩

end SC.WeightRAM
