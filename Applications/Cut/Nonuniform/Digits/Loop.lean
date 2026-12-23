import Applications.Cut.Nonuniform.Digits.Divide

/-! The digit count is a proof bound. The machine stops on the first
zero quotient without computing an integer logarithm. -/
namespace SC.Digits
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open SC.MeshRAM (slots)

variable {w p a k i : ℕ} {s b t : Scores.State} {z q : ℚ}

def loop : Block := .loop (.test .lt ![15,19]) body

theorem loop_spec {B : ℕ} (h : Live s p a z) (le : a ≤ B) (small : a < 4^k)
    (fit : p+(pieces k a z).length < 2^w) :
    ∃ d, ExecWithin w loop s d (k*(bodyCost B+2)+2) ∧ Wrote s d p (pieces k a z) := by
  induction k generalizing p a z s with
  | zero =>
    have e : a = 0 := by simpa using small
    subst a
    rw [zero]
    rw [Nat.zero_mul]
    exact ⟨s,(show Exec w loop s s 2 from .loop_exit ((lt_eval w h.zero h.arg).trans (by simp))).within,Wrote.nil h.ptr⟩
  | succ k ih =>
    by_cases e : a = 0
    · subst a
      rw [zero]
      exact ⟨s,(show Exec w loop s s 2 from .loop_exit ((lt_eval w h.zero h.arg).trans (by simp))).within.mono (by omega),
        Wrote.nil h.ptr⟩
    rw [step,List.length_append,List.length_replicate] at fit
    rw [step]
    obtain ⟨b,run,next,out⟩ := body_spec h le (show p+a%4 < 2^w by omega)
    have bound : a/4 < 4^k :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at small)
    obtain ⟨d,tail,all⟩ := ih next ((Nat.div_le_self _ _).trans le) bound (by omega)
    have guard := (lt_eval w h.zero h.arg).trans (show _ = some true by
      simp [Nat.pos_of_ne_zero e])
    rw [Nat.succ_mul,show k*(bodyCost B+2)+(bodyCost B+2)+2 =
      bodyCost B+(k*(bodyCost B+2)+2)+2 by omega]
    refine ⟨d,.loop_iter guard run tail,out.join ?_⟩
    simpa only [List.length_replicate] using all

end SC.Digits
