module
public import Algorithms.Machine.Denominator.Nearest
public import Algorithms.Machine.IntegerSearch.Rounded

/-! Compute the unsigned remainder to the nearest integer and prepare
the guard and numerator for inversion. -/
@[expose] public section
namespace RAMLib.Algebraic.Denominator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {r w D B : ℕ} {u : Fin 7 ↪ Fin r} {acc : Fin r} {s d : Data (ordered ℚ) r} {x : ℚ}

def finish (u : Fin 7 ↪ Fin r) : Code (ordered ℚ) r :=
  .seq (.op (.const (u 1) (.rational 1))) <|
  .seq (.op (.alu .sub (u 3) ![u 3,u 0])) <|
  .seq (.op (.alu .sub (u 4) ![u 1,u 3])) <| .seq (takeMin (u 3) (u 4))
    (.op (.const (u 2) (.rational 0)))

def remainder (u : Fin 7 ↪ Fin r) : Code (ordered ℚ) r :=
  .seq (IntegerSearch.ceil u) (finish u)

structure Rem (u : Fin 7 ↪ Fin r) (x : ℚ) (d : Data (ordered ℚ) r) : Prop where
  gapVal : d.regs (u 3) = .inr (gap x)
  one : d.regs (u 1) = .inr 1
  zero : d.regs (u 2) = .inr 0

theorem finish_spec (w : ℕ) (arg : s.regs (u 0) = .inr x)
    (val : s.regs (u 3) = .inr (⌈x⌉₊ : ℚ)) :
    ∃ d, Exec w (finish u) s d 6 ∧ Rem u x d := by
  let z := (⌈x⌉₊ : ℚ) - x
  let a := s.set (u 1) (.inr 1)
  let b := a.set (u 3) (.inr z)
  let c := b.set (u 4) (.inr (1-z))
  have diff := exec_sub (w := w) (s := a) (dst := u 3) (a := u 3) (b := u 0)
    (x := (⌈x⌉₊ : ℚ)) (y := x) (by simp [a,Data.set,val]) (by simp [a,Data.set,arg])
  have other := exec_sub (w := w) (s := b) (dst := u 4) (a := u 1) (b := u 3)
    (x := 1) (y := z) (by simp [a,b,Data.set]) (by simp [b,Data.set])
  obtain ⟨d,pick,y,fr⟩ := takeMin_spec (s := c) (a := u 3) (b := u 4) (x := z) (y := 1-z) w
    (by simp [c,b,Data.set]) (by simp [c,Data.set])
  have one : d.regs (u 1) = .inr 1 := by rw [fr.reg _ (by simp)]; simp [a,b,c,Data.set]
  refine ⟨_,thenDo 5 exec_one (diff.seq (other.seq (pick.seq exec_zero))),?_,?_,?_⟩ <;>
    simp [Data.set,y,one,gap,z]

def fee (B : ℕ) := 11*Nat.clog 2 B+17

theorem remainder_spec (w : ℕ) (arg : s.regs (u 0) = .inr x)
    (le : ⌈x⌉₊ ≤ B) (free : ∀ i, acc ≠ u i) :
    ∃ d, ExecWithin w (remainder u) s d (fee B) ∧ Rem u x d ∧ d.regs acc = s.regs acc := by
  obtain ⟨a,up,val⟩ := IntegerSearch.ceil_spec w arg
  have input := ((IntegerSearch.ceil_frame up.within).reg (u 0) (by simp)).trans arg
  obtain ⟨d,rest,h⟩ := finish_spec w input val
  have run : ExecWithin w (remainder u) s d (fee B) := by
    apply (up.seq rest).within.mono
    have := Nat.clog_mono_right 2 le
    unfold fee IntegerSearch.ceilCost
    split <;> omega
  refine ⟨d,run,h,Frame.reg_of_untouched run _ ?_⟩
  simp [remainder,finish,IntegerSearch.ceil,IntegerSearch.init,IntegerSearch.locate,
    IntegerSearch.grow,IntegerSearch.widenStep,IntegerSearch.narrow,IntegerSearch.halve,
    IntegerSearch.probe,takeMin,replaceIf,Cslib.Program.Code.ops,Frame.destination,
    fun i => (free i).symm]

end RAMLib.Algebraic.Denominator
