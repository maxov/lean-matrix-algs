module
public import Algorithms.Numerics.Denominator.Remainder

/-! During rational reduction the accumulated product times the current
denominator equals the input denominator. Its logarithm pays for the loop. -/
@[expose] public section
namespace RAMLib.Algebraic.Denominator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {r w D B : ℕ} {u : Fin 7 ↪ Fin r} {acc : Fin r} {s d : Data (ordered ℚ) r} {x : ℚ}

def step (u : Fin 7 ↪ Fin r) (acc : Fin r) : Code (ordered ℚ) r :=
  .seq (.op (.alu .div (u 0) ![u 1,u 3])) <|
  .seq (.op (.alu .mul acc ![acc,u 0])) (remainder u)

def loop (u : Fin 7 ↪ Fin r) (acc : Fin r) : Code (ordered ℚ) r :=
  .loop (.test .lt ![u 2,u 3]) (step u acc)

structure Live (u : Fin 7 ↪ Fin r) (acc : Fin r) (D : ℕ) (x : ℚ)
    (s : Data (ordered ℚ) r) : Prop extends Rem u x s where
  value : s.regs acc = .inr ((D : ℚ) / x.den)
  bound : x.den ≤ D
  nonneg : 0 ≤ x

theorem step_spec (w : ℕ) (h : Live u acc D x s) (le : D ≤ B) (free : ∀ i, acc ≠ u i)
    (pos : 0 < gap x) :
    ∃ d, ExecWithin w (step u acc) s d (1+(1+fee B)) ∧ Live u acc D (gap x)⁻¹ d := by
  obtain ⟨half,eq,small⟩ := inverse x pos
  have div := exec_div (w := w) (dst := u 0) h.one h.gapVal pos.ne'
  rw [one_div] at div
  let a := s.set (u 0) (.inr (gap x)⁻¹)
  have inv : a.regs (u 0) = .inr (gap x)⁻¹ := by simp [a,Data.set]
  have val : a.regs acc = .inr ((D : ℚ) / x.den) := by simp [a,Data.set,free,h.value]
  have mul := exec_mul (w := w) (dst := acc) val inv
  let b := a.set acc (.inr ((D : ℚ) / x.den * (gap x)⁻¹))
  have input : b.regs (u 0) = .inr (gap x)⁻¹ := by simp [b,Data.set,(free _).symm,inv]
  obtain ⟨d,run,rem,save⟩ := remainder_spec w input (small.trans (h.bound.trans le)) free
  have prod : (D : ℚ) / x.den * (gap x)⁻¹ = D / ((gap x)⁻¹).den := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr ((gap x)⁻¹).den_ne_zero),mul_assoc,eq,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr x.den_ne_zero)]
  refine ⟨_,div.within.seq (mul.within.seq run),rem,?_,by have := h.bound; omega,(inv_pos.mpr pos).le⟩
  rw [save]
  simp [b,Data.set,prod]

theorem shrinks {a b : ℕ} (pos : 0 < a) (h : 2*a ≤ b) : Nat.clog 2 a + 1 ≤ Nat.clog 2 b := by
  have bound := Nat.le_pow_clog Nat.one_lt_two b
  cases e : Nat.clog 2 b with
  | zero => rw [e,pow_zero] at bound; omega
  | succ k =>
    rw [e,pow_succ] at bound
    exact Nat.succ_le_succ ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega))

def potential (B : ℕ) (x : ℚ) := Nat.clog 2 x.den * (1+(1+fee B)+2)

theorem loop_spec (w : ℕ) (h : Live u acc D x s) (le : D ≤ B) (free : ∀ i, acc ≠ u i) :
    ∃ d, ExecWithin w (loop u acc) s d (potential B x+2) ∧ d.regs acc = .inr (D : ℚ) := by
  let test : Cond (ordered ℚ) r := .test .lt ![u 2,u 3]
  have guard (y : ℚ) (a : Data (ordered ℚ) r) (ha : Live u acc D y a) :
      test.eval w a = some (decide (0 < gap y)) := lt_eval w ha.zero ha.gapVal
  obtain ⟨y,d,run,live,stop⟩ := Cslib.Program.ExecWithin.loop_potential_state
    (I := instructionSet (M := ordered ℚ) w r) (t := test) (body := step u acc)
    (Live u acc D) (potential B) (by
      intro y a ha yes
      change test.eval w a = some true at yes
      have pos : 0 < gap y := by simpa [guard y a ha] using yes
      obtain ⟨b,iter,ok⟩ := step_spec w ha le free pos
      refine ⟨_,b,_,iter,ok,?_⟩
      have lt := shrinks ((gap y)⁻¹).den_pos (inverse y pos).1
      have pay := Nat.mul_le_mul_right (1+(1+fee B)+2) lt
      rw [Nat.succ_mul] at pay
      unfold potential
      omega) h (by
      intro y a ha no
      change ¬test.eval w a = some true at no
      change test.eval w a = some false
      simpa [guard y a ha] using no)
  change test.eval w d = some false at stop
  have zero : gap y = 0 := le_antisymm (by simpa [guard y d live] using stop) (gap_nonneg live.nonneg)
  exact ⟨_,run,by simpa [gap_zero zero] using live.value⟩

end RAMLib.Algebraic.Denominator
