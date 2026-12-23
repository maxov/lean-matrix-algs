module
public import Algorithms.Machine.Randomness.Online.Assembly
public import Algorithms.Machine.Randomness.Online.Bound

/-! A loop with a state-dependent stopping test. The fuel in the
proof bounds the number of successful iterations. It need not be
stored on the machine. Each iteration may have its own sampling law. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic Flat
noncomputable section
variable {r n pc H T k : ℕ} {s : Source} {p : Program r} {x : Data r}
    {v : Score (Exit r)} {test : GenericRAM.Cond real r} {body : Block r}
    {S : Type} {a : S} {ε δ : ℝ}

theorem Bound.adaptiveLoop (place : Placed s p pc (.loop test body))
    (timed : v.deadline = true) (risk : 0 ≤ ε) (tail : 0 ≤ δ)
    (I : ℕ → S → Data r → Prop) (active : S → Bool) (start : I n a x)
    (guard : ∀ i b z, I i b z → test.eval s.width z = some (active b))
    (stop : ∀ b z, I 0 b z → active b = false)
    (update : ∀ i b z, I (i+1) b z → active b = true → ∀ U (d : ℝ), 0 ≤ d →
      (∀ c y, I i c y → Bound (step s p) v (pc+2+body.size,y) H U d) →
      Bound (step s p) v (pc+2,z) H (k+U) (ε+d))
    (done : ∀ i b z, I i b z → active b = false →
      Bound (step s p) v (pc+(Block.loop test body).size,z) H T δ) :
    Bound (step s p) v (pc,x) H (n*(k+2)+2+T) (n*ε+δ) := by
  have free (t : ℕ) : v.pay t 0 = 0 := by simp [Score.pay,(v.limited timed).1]
  induction n generalizing a x with
  | zero =>
    have no := stop _ _ start
    have h := Bound.chain (place.exit ((guard _ _ _ start).trans (congrArg some no))) (done _ _ _ start no)
    simpa only [free,Nat.cast_zero,Nat.zero_mul,Nat.zero_add,zero_mul,zero_add] using h
  | succ n ih =>
    cases yes : active a with
    | false =>
      have h := Bound.chain (place.exit ((guard _ _ _ start).trans (congrArg some yes))) (done _ _ _ start yes)
      rw [free,zero_add] at h
      exact h.mono le_rfl (by omega) (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) risk))
    | true =>
      have h := Bound.next (place.enter ((guard _ _ _ start).trans (congrArg some yes)))
        (update n a x start yes (1+(n*(k+2)+2+T)) (n*ε+δ)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) risk) tail) (by
            intro c y next
            simpa only [free,zero_add] using Bound.next place.back (ih next)))
      rw [free,zero_add] at h
      rw [Nat.cast_succ,add_mul (n:ℝ),one_mul,add_comm ((n:ℝ)*ε),add_assoc ε]
      exact h.mono le_rfl (by rw [Nat.succ_mul]; omega) le_rfl

end
end RAMLib.Online
