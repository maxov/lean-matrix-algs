module
public import Algorithms.Numerics.Denominator.Invariant

/-! Read a rational as one field value and recover its reduced denominator.
Only the seven search registers and the accumulator can change. -/
@[expose] public section
namespace RAMLib.Algebraic.Denominator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {r w D B : ℕ} {u : Fin 7 ↪ Fin r} {acc : Fin r} {s d : Data (ordered ℚ) r} {x : ℚ}

def magnitude (u : Fin 7 ↪ Fin r) : Code (ordered ℚ) r :=
  .seq (.op (.const (u 2) (.rational 0)))
    (.branch (.test .lt ![u 0,u 2]) (.op (.alu .neg (u 0) ![u 0])) .skip)

theorem magnitude_spec (w : ℕ) (arg : s.regs (u 0) = .inr x) :
    ∃ d, Exec w (magnitude u) s d 3 ∧ d.regs (u 0) = .inr |x| := by
  let b := s.set (u 2) (.inr 0)
  have val : b.regs (u 0) = .inr x := by simp [b,Data.set,arg]
  have test := lt_eval w val (b := u 2) (y := 0) (by simp [b,Data.set])
  by_cases neg : x < 0
  · rw [abs_of_neg neg]
    rw [decide_eq_true neg] at test
    exact ⟨_,exec_zero.seq (.branch_pos test (exec_neg val)),by simp [Data.set]⟩
  rw [abs_of_nonneg (not_lt.mp neg)]
  exact ⟨b,exec_zero.seq (.branch_neg (test.trans (by simp [neg])) .skip),val⟩

def program (u : Fin 7 ↪ Fin r) (acc : Fin r) : Code (ordered ℚ) r :=
  .seq (magnitude u) <| .seq (.op (.const acc (.rational 1)))
    (.seq (remainder u) (loop u acc))

def limit (x : ℚ) := max ⌈|x|⌉₊ x.den
def cost (x : ℚ) := 3+(1+(fee (limit x)+(potential (limit x) |x|+2)))

theorem program_spec (w : ℕ) (arg : s.regs (u 0) = .inr x) (free : ∀ i, acc ≠ u i) :
    ∃ d, ExecWithin w (program u acc) s d (cost x) ∧ d.regs acc = .inr (x.den : ℚ) := by
  obtain ⟨a,mag,y⟩ := magnitude_spec w arg
  have put := exec_one (w := w) (s := a) (dst := acc)
  have val : (a.set acc (.inr 1)).regs (u 0) = .inr |x| := by simp [Data.set,(free _).symm,y]
  obtain ⟨b,init,rem,save⟩ := remainder_spec w val (le_max_left _ x.den) free
  have live : Live u acc x.den |x| b := by
    refine ⟨rem,?_,(abs_den x).le,abs_nonneg _⟩
    rw [save,abs_den]
    simp [Data.set]
  obtain ⟨d,run,out⟩ := loop_spec w live (le_max_right ⌈|x|⌉₊ _) free
  exact ⟨d,mag.within.seq (put.within.seq (init.seq run)),out⟩

theorem frame {b : ℕ} (run : ExecWithin w (program u acc) s d b) :
    Frame (insert acc (Set.range u)) ∅ s d := by
  have all := Frame.scratch run {acc,u 0,u 1,u 2,u 3,u 4,u 5,u 6} (by
    simp [program,magnitude,loop,step,remainder,finish,takeMin,IntegerSearch.ceil,IntegerSearch.init,
      IntegerSearch.locate,IntegerSearch.grow,IntegerSearch.widenStep,IntegerSearch.narrow,
      IntegerSearch.halve,IntegerSearch.probe,replaceIf,Cslib.Program.Code.ops,Frame.destination])
  apply all.mono _ le_rfl
  intro i hi
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem bound (x : ℚ) : cost x ≤ 23*(Nat.clog 2 (limit x)+1)^2 := by
  have le := Nat.clog_mono_right 2 (show x.den ≤ limit x from le_max_right ..)
  unfold cost fee potential
  rw [abs_den]
  unfold fee
  nlinarith [Nat.mul_le_mul_right (11 * Nat.clog 2 (limit x) + 21) le]

end RAMLib.Algebraic.Denominator
