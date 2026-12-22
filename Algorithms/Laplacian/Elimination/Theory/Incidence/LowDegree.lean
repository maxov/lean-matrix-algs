import Algorithms.Laplacian.Elimination.Theory.Incidence.ScanTail
import Algorithms.Laplacian.Elimination.Theory.Incidence.Degrees

/-! Joint finite law of the low-degree factor and the work of the
accelerated weighted searches. No independence between pivots is needed. -/
namespace GraphAlgorithms.Elim.Low
open Finset Incidence
noncomputable section
variable {n M m r k : ℕ} {V : Finset (Fin n)} {a : Store n}

abbrev Outcome (n : ℕ) := Store n × ℕ

def charge (a : Store n) (i : Fin n) (t : Tape (degree a.edges i)) (z : Outcome n) : Outcome n :=
  (z.1,shortCost (weights a.edges i) t + z.2)

def eval : ℕ → Finset (Fin n) → Store n → (Outcome n → ℝ) → ℝ
  | 0, _, s, f => f (s,0)
  | q+1, U, s, f =>
    (∑ i ∈ eligible U s, ∑ t, prob (weights s.edges i) t *
      eval q (U.erase i) (s.step i t) (f ∘ charge s i t)) / (eligible U s).card

def joint (V : Finset (Fin n)) (s : Store n) (f : Outcome n → ℝ) := eval V.card V s f

theorem joint_step (ne : V.Nonempty) (a : Store n) (f : Outcome n → ℝ) :
    joint V a f = (∑ i ∈ eligible V a, ∑ t, prob (weights a.edges i) t *
      joint (V.erase i) (a.step i t) (f ∘ charge a i t)) / (eligible V a).card := by
  unfold joint
  conv_lhs => rw [← Nat.sub_add_cancel (card_pos.mpr ne),eval]
  congr 1
  exact sum_congr rfl fun _ hi => by rw [card_erase_of_mem (member hi)]

theorem joint_empty (a : Store n) (f : Outcome n → ℝ) : joint ∅ a f = f (a,0) := by
  simp [joint,eval]

theorem marginal (V : Finset (Fin n)) (a : Store n) (f : Store n → ℝ) :
    joint V a (fun z => f z.1) = run V a f := by
  induction V using Finset.strongInductionOn generalizing a with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [joint_empty,run_empty]
    rw [joint_step ne,unfold_run ne]
    congr 1
    refine sum_congr rfl fun i hi => sum_congr rfl fun t _ => ?_
    exact congrArg (_ * ·) (ih _ (erase_ssubset (member hi)) _)

theorem joint_const (V : Finset (Fin n)) (s : Store n) (c : ℝ) :
    joint V s (fun _ => c) = c := (marginal V s (fun _ => c)).trans (run_const V s c)

theorem joint_mono {f g : Outcome n → ℝ} (h : ∀ z, Path V a z.1 → f z ≤ g z) :
    joint V a f ≤ joint V a g := by
  induction V using Finset.strongInductionOn generalizing a f g with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [joint_empty,joint_empty]
      exact h _ (.stop _)
    rw [joint_step ne,joint_step ne]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun i hi => sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ (weights_pos _ _) _)
    exact ih _ (erase_ssubset (member hi)) (fun y path => h (charge a i t y) (.step hi t path))

theorem joint_add (V : Finset (Fin n)) (a : Store n) (f g : Outcome n → ℝ) :
    joint V a (fun z => f z + g z) = joint V a f + joint V a g := by
  induction V using Finset.strongInductionOn generalizing a f g with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [joint_empty,joint_empty,joint_empty]
    rw [joint_step ne,joint_step ne,joint_step ne,← add_div,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp only [Function.comp_def,ih _ (erase_ssubset (member hi)),mul_add,sum_add_distrib]

theorem joint_scale (V : Finset (Fin n)) (a : Store n) (c : ℝ) (f : Outcome n → ℝ) :
    joint V a (fun z => c * f z) = c * joint V a f := by
  induction V using Finset.strongInductionOn generalizing a f with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · rw [joint_empty,joint_empty]
    rw [joint_step ne,joint_step ne,← mul_div_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [Function.comp_def,ih _ (erase_ssubset (member hi))]
    ring

def scale (M : ℕ) := 6*(M.sqrt+1)

theorem exponential (le : a.edges.length ≤ M) (f : Outcome n → ℝ) (c : ℝ)
    (h : ∀ z, f z ≤ Real.exp (c + ((z.2:ℝ)-2*((z.1.draws:ℝ)-a.draws))/(2*scale M))) :
    joint V a f ≤ Real.exp c := by
  induction V using Finset.strongInductionOn generalizing a f c with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · simpa [joint_empty] using h (a,0)
    let C := (scale M:ℝ)
    have pos : 0 < C := by unfold C scale; positivity
    have bound (i) (hi : i ∈ eligible V a) :
        (∑ t, prob (weights a.edges i) t *
          joint (V.erase i) (a.step i t) (f ∘ charge a i t)) ≤ Real.exp c := by
      let d := degree a.edges i
      let W := weights a.edges i
      have small : scale d ≤ scale M := Nat.mul_le_mul_left _ (Nat.succ_le_succ
        (Nat.sqrt_le_sqrt (show d ≤ M from (List.length_filter_le _ _).trans le)))
      have exp : (∑ t, prob W t * Real.exp ((shortCost W t:ℝ)/(2*C))) ≤ Real.exp (d/C) :=
        capped_exp W (weights_pos _ _) (scale d) pos fun _ =>
          Nat.cast_le.mpr ((min_le_right _ _).trans small)
      have step := mul_le_mul_of_nonneg_left exp (Real.exp_pos (c - d/C)).le
      rw [← Real.exp_add,sub_add_cancel,mul_sum] at step
      refine (sum_le_sum ?_).trans step
      intro t _
      rw [mul_left_comm,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left
        (ih _ (erase_ssubset (member hi)) (a := a.step i t) (by simpa [Store.step,size])
          _ _ ?_) (prob_nonneg _ (weights_pos _ _) _)
      intro z
      refine (h _).trans_eq (congrArg Real.exp ?_)
      simp only [charge,Store.step,Nat.cast_add,d,W]
      change _ = _ + _ / (2*C)
      unfold C at pos ⊢
      field_simp
      ring
    rw [joint_step ne,div_le_iff₀ (by exact_mod_cast card_pos.mpr (Low.nonempty ne a) :
      0 < ((eligible V a).card:ℝ))]
    exact (sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

end
end GraphAlgorithms.Elim.Low
