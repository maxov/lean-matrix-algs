module
public import Algorithms.Foundations.Probability.Batch

/-! Uniform draws as a special case of the product law for
independent batches. The continuation may inspect the whole buffer. -/
@[expose] public section
noncomputable section

open scoped Classical in
def RAMLib.Random.miss (P : Prop) : ℝ := if P then 0 else 1

namespace RAMLib.Random.Batch
open Finset
variable {α : Type} [Fintype α] {n : ℕ}
theorem uniform (f : (Fin n → α) → ℝ) :
    law (fun _ => (Fintype.card α : ℝ)⁻¹) n f = mean f := by
  simp only [law,prod_const,card_univ,Fintype.card_fin,mean,Fintype.card_fun,Nat.cast_pow,
    ← mul_sum,inv_pow,div_eq_mul_inv]
  rw [mul_comm]
theorem uniform_step (f : α → ℝ) :
    (∑ a, (Fintype.card α : ℝ)⁻¹ * f a) = mean f := by
  rw [← mul_sum,mean,div_eq_mul_inv,mul_comm]

theorem mean_cons (f : (Fin (n+1) → α) → ℝ) :
    mean f = mean (fun b => mean (fun t => f (Fin.cons b t))) := by
  rw [← uniform,cons]
  simp only [uniform,uniform_step]

theorem verify_uniform (P : ℕ → (Fin n → α) → ℝ → Prop)
    (one : ∀ (i : Fin n) t (g : α → ℝ),
      (∀ b, P (i.val+1) (Function.update t i b) (g b)) → P i.val t (mean g))
    (f : (Fin n → α) → ℝ) (done : ∀ t, P n t (f t)) (seed : Fin n → α) :
    P 0 seed (mean f) := by
  rw [← uniform]
  exact verify _ P (fun i t g h => by rw [uniform_step]; exact one i t g h) f done seed

end RAMLib.Random.Batch
