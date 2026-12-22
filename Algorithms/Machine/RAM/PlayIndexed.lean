module

public import Algorithms.Foundations.Probability.TapeSuffix
public import Algorithms.Machine.RAM.Loop

/-! Iterate an adaptive process over an indexed tape. The body owns
its counter and the guard may use any representation of the index. -/
public section
namespace RAMLib
open Cslib.GenericRAM
variable {M : Model} {r n b : ℕ} {w : M.Config} {S Ω : Type}
    {body : Code M r} {c : Cond M r} {s : Data M r} {x : S}

theorem playIndexed (step : S → Ω → S) (tape : Fin n → Ω)
    (I : ℕ → S → Data M r → Prop)
    (guard : ∀ i y d, i ≤ n → I i y d → c.eval w d = some (decide (i < n)))
    (run : ∀ i : Fin n, ∀ y d, I i.val y d →
      ∃ u, ExecWithin w body d u b ∧ I (i.val+1) (step y (tape i)) u)
    (start : I 0 x s) :
    ∃ t, ExecWithin w (.loop c body) s t (n*(b+2)+2) ∧ I n (SC.play step n x tape) t := by
  suffices ∀ k (a : Fin k → Ω), SC.TapeSuffix tape a → ∀ y d, I (n-k) y d →
      ∃ t, ExecWithin w (.loop c body) d t (k*(b+2)+2) ∧ I n (SC.play step k y a) t by
    exact this n tape (.refl _) x s (by simpa using start)
  intro k
  induction k with
  | zero =>
    intro a _ y d h
    simp only [Nat.sub_zero] at h
    rw [Nat.zero_mul,Nat.zero_add]
    exact ⟨d,.loop_exit ((guard n y d le_rfl h).trans (by simp)),h⟩
  | succ k ih =>
    intro a suf y d h
    have le := suf.le
    have test := guard _ _ _ (Nat.sub_le ..) h
    obtain ⟨u,first,next⟩ := run ⟨n-(k+1),by omega⟩ y d h
    dsimp only at next
    rw [← suf.head,show n-(k+1)+1 = n-k by omega] at next
    obtain ⟨t,tail,out⟩ := ih _ suf.tail _ _ next
    have go := Cslib.Program.ExecWithin.loop_iter (I := instructionSet (M := M) w r) (t := c) (body := body)
      (test.trans (congrArg some (decide_eq_true (by omega)))) first tail
    exact ⟨t,go.mono (by rw [Nat.succ_mul]; omega),out⟩

end RAMLib
