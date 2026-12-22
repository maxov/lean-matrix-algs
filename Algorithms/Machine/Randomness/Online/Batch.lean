module
public import Algorithms.Machine.Randomness.Online.Interval
public import Algorithms.Foundations.Probability.Uniform

/-! A loop drawing one independent source digit before a deterministic
update. The continuation can inspect both the table and the live RAM.
The per-step budget includes the conditional branch and the back edge. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic Flat Random
noncomputable section

variable {r n pc H T k : ℕ} {s : Source} {p : Program r} {x : Data r}
    {v : Score (Exit r)} {test : GenericRAM.Cond real r} {j : Fin r} {c : CPU r}

def Flat.Block.batch (test : GenericRAM.Cond real r) (j : Fin r) (c : CPU r) : Block r :=
  .loop test (.seq (.draw j) (.cpu c))

def batchTime (s : Source) (k n : ℕ) := (s.cost+k+3)*n+2

theorem Bound.batch (place : Placed s p pc (.batch test j c))
    (I : ℕ → (Fin n → s.Digit) → Data r → Prop) (seed : Fin n → s.Digit)
    (start : I 0 seed x)
    (guard : ∀ i t z, I i t z → test.eval s.width z = some (decide (i < n)))
    (update : ∀ (i : Fin n) t z, I i.val t z → ∀ a : s.Digit, ∃ y,
      GenericRAM.ExecWithin s.width c (z.set j (.inl a.val)) y k ∧
      I (i.val+1) (Function.update t i a) y)
    (f : (Fin n → s.Digit) → ℝ)
    (done : ∀ t z, I n t z → Bound (step s p) v (pc+(Block.batch test j c).size,z) H T (f t)) :
    Bound (step s p) v (pc,x) H (batchTime s k n+T) (v.pay (batchTime s k n) n + mean f) := by
  let P (i : ℕ) (t : Fin n → s.Digit) (a : ℝ) := ∀ z, I i t z →
    Bound (step s p) v (pc,z) H (batchTime s k (n-i)+T) (v.pay (batchTime s k (n-i)) (n-i)+a)
  have last (t) : P n t (f t) := by
    intro z hz
    simp only [Nat.sub_self,batchTime,mul_zero,zero_add]
    exact Bound.chain (place.exit ((guard n t z hz).trans (by simp))) (done t z hz)
  have one (i : Fin n) t (g : s.Digit → ℝ)
      (ih : ∀ a, P (i.val+1) (Function.update t i a) (g a)) : P i.val t (mean g) := by
    intro z hz
    let m := n-(i.val+1)
    let d := batchTime s k m
    have next (a : s.Digit) : Bound (step s p) v (pc+2+1,z.set j (.inl a.val))
        (H-1) (k+(1+(d+T))) (v.pay k 0 + (v.pay 1 0 + (v.pay d m + g a))) := by
      obtain ⟨y,run,ok⟩ := update i t z hz a
      have back := Bound.next place.back (ih a y ok)
      simp only [Block.size,← Nat.add_assoc] at back
      exact (Bound.cpu place.body.right run back).mono
        (by omega) (by rw [Nat.add_assoc 1]) le_rfl
    have h := Bound.next (place.enter ((guard _ t z hz).trans (by simp)))
      (Bound.draw place.body.left.request next)
    have eq : batchTime s k (n-i.val) = 1+(s.cost+1+(k+(1+d))) := by
      unfold d batchTime
      rw [show n-i.val = m+1 by unfold m; omega,Nat.mul_succ]
      omega
    refine h.mono le_rfl (by rw [eq]; omega) ?_
    rw [mean_add,mean_const,mean_add,mean_const,mean_add,mean_const,eq,
      show n-i.val = m+1 by unfold m; omega]
    simp only [← add_assoc,← Score.pay_add]
    simp [Nat.add_comm,Nat.add_left_comm]
  exact Batch.verify_uniform P one f last seed x start

end
end RAMLib.Online
