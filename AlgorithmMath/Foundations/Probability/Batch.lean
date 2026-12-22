module
public import AlgorithmMath.Foundations.Probability.Finite
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Expose the next entry of a product distribution while preserving
the prefix already written by an implementation. -/
@[expose] public section
namespace RAMLib.Random.Batch
open Finset
noncomputable section
variable {β : Type} [Fintype β] {d k : ℕ}

def law (m : β → ℝ) (k : ℕ) (f : (Fin k → β) → ℝ) :=
  ∑ z, (∏ i, m (z i)) * f z

@[simp] theorem nil (m : β → ℝ) (f : (Fin 0 → β) → ℝ) :
    law m 0 f = f Fin.elim0 := by
  simp [law,Subsingleton.elim (default : Fin 0 → β) Fin.elim0]

theorem cons (m : β → ℝ) (f : (Fin (k+1) → β) → ℝ) :
    law m (k+1) f = ∑ b, m b * law m k (fun z => f (Fin.cons b z)) := by
  unfold law
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => β)),Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp [Fin.prod_univ_succ,Fin.consEquiv_apply,mul_assoc]

omit [Fintype β] in
section
def fill (i : ℕ) (t : Fin d → β) (z : Fin k → β) (j : Fin d) :=
  if h : i ≤ j.val ∧ j.val-i < k then z ⟨j.val-i,h.2⟩ else t j

@[simp] theorem fill_nil (i : ℕ) (t : Fin d → β) (z : Fin 0 → β) : fill i t z = t := by
  funext j; simp [fill]

@[simp] theorem fill_zero (t z : Fin d → β) : fill 0 t z = z := by
  funext j; simp [fill]

theorem fill_cons (i : Fin d) (t : Fin d → β) (z : Fin k → β) (b : β) :
    fill i.val t (Fin.cons b z) = fill (i.val+1) (Function.update t i b) z := by
  funext j
  by_cases e : j = i
  · subst j; simp [fill]
  simp only [fill,Function.update_of_ne e]
  split
  · next l =>
    rw [dite_eq_left (by omega)]
    have he : (⟨j.val-i.val,l.2⟩ : Fin (k+1)) =
        (⟨j.val-(i.val+1),by omega⟩ : Fin k).succ := by ext; simp; omega
    rw [he,Fin.cons_succ]
  rw [dite_eq_right (by omega)]

end

/-- The predicate can include a machine state, a prefix-dependent cost
and a continuation. The batch size can be zero even for an empty alphabet. -/
theorem verify (m : β → ℝ) (P : ℕ → (Fin d → β) → ℝ → Prop)
    (one : ∀ (i : Fin d) t (g : β → ℝ),
      (∀ b, P (i.val+1) (Function.update t i b) (g b)) → P i.val t (∑ b, m b*g b))
    (f : (Fin d → β) → ℝ) (done : ∀ t, P d t (f t)) (seed : Fin d → β) :
    P 0 seed (law m d f) := by
  have go (k i : ℕ) (t : Fin d → β) (eq : i+k = d) :
      P i t (law m k (fun z => f (fill i t z))) := by
    induction k generalizing i t with
    | zero =>
      rw [nil,fill_nil,show i = d by omega]
      exact done _
    | succ k ih =>
      rw [cons]
      apply one ⟨i,by omega⟩
      intro b
      simpa only [fill_cons (⟨i,by omega⟩ : Fin d)] using
        ih (i+1) (Function.update t ⟨i,by omega⟩ b) (by omega)
  simpa only [fill_zero] using go d 0 seed (by omega)

end
end RAMLib.Random.Batch
