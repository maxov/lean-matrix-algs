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

def loopTime (k n : ℕ) := (k+2)*n+2

/-- A counted loop with an arbitrary uniform sampler as its body.
The body may itself use a loop and draw several source digits. -/
theorem Bound.uniformLoop {β : Type} [Fintype β] [Nonempty β] {q : ℕ} {body : Block r}
    (place : Placed s p pc (.loop test body))
    (I : ℕ → (Fin n → β) → Data r → Prop) (seed : Fin n → β) (start : I 0 seed x)
    (guard : ∀ i t z, I i t z → test.eval s.width z = some (decide (i < n)))
    (update : ∀ (i : Fin n) t z, I i.val t z → ∀ U (g : β → ℝ),
      (∀ a y, I (i.val+1) (Function.update t i a) y →
        Bound (step s p) v (pc+2+body.size,y) H U (g a)) →
      Bound (step s p) v (pc+2,z) H (k+U) (v.pay k q + mean g))
    (f : (Fin n → β) → ℝ)
    (done : ∀ t z, I n t z → Bound (step s p) v (pc+(Block.loop test body).size,z) H T (f t)) :
    Bound (step s p) v (pc,x) H (loopTime k n+T) (v.pay (loopTime k n) (q*n) + mean f) := by
  let P (i : ℕ) (t : Fin n → β) (a : ℝ) := ∀ z, I i t z →
    Bound (step s p) v (pc,z) H (loopTime k (n-i)+T) (v.pay (loopTime k (n-i)) (q*(n-i))+a)
  have last (t) : P n t (f t) := by
    intro z hz
    simp only [Nat.sub_self,loopTime,mul_zero,zero_add]
    exact Bound.chain (place.exit ((guard n t z hz).trans (by simp))) (done t z hz)
  have one (i : Fin n) t (g : β → ℝ)
      (ih : ∀ a, P (i.val+1) (Function.update t i a) (g a)) : P i.val t (mean g) := by
    intro z hz
    let m := n-(i.val+1)
    let d := loopTime k m
    have h := Bound.next (place.enter ((guard _ t z hz).trans (by simp)))
      (update i t z hz (1+(d+T)) (fun a => v.pay 1 0 + (v.pay d (q*m) + g a))
        (fun a y hy => Bound.next place.back (ih a y hy)))
    have eq : loopTime k (n-i.val) = 1+(k+(1+d)) := by
      unfold d loopTime
      rw [show n-i.val = m+1 by unfold m; omega,Nat.mul_succ]
      omega
    refine h.mono le_rfl (by rw [eq]; omega) ?_
    rw [mean_add,mean_const,mean_add,mean_const,eq,
      show n-i.val = m+1 by unfold m; omega,Nat.mul_succ]
    simp only [← add_assoc,← Score.pay_add]
    simp [Nat.add_comm,Nat.add_left_comm]
  exact Batch.verify_uniform P one f last seed x start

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
  have eq : batchTime s k n = loopTime (s.cost+1+k) n := by
    unfold loopTime batchTime
    rw [show s.cost+1+k+2 = s.cost+k+3 by omega]
  rw [eq]
  refine (Bound.uniformLoop (q := 1) (k := s.cost+1+k) place I seed start guard ?_ f done).mono
    le_rfl le_rfl (by simp)
  intro i t z hz U g cont
  have next (a : s.Digit) : Bound (step s p) v (pc+2+1,z.set j (.inl a.val))
      (H-1) (k+U) (v.pay k 0 + g a) := by
    obtain ⟨y,run,ok⟩ := update i t z hz a
    have back := cont a y ok
    simp only [Block.size,← Nat.add_assoc] at back
    exact (Bound.cpu place.body.right run back).mono (by omega) le_rfl le_rfl
  have h := Bound.draw place.body.left.request next
  refine h.mono le_rfl (by omega) ?_
  rw [mean_add,mean_const,← add_assoc,← Score.pay_add,add_zero]

end
end RAMLib.Online
