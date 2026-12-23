import Algorithms.Solvers.ConjugateGradient.Theory.Orthogonality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Krylov optimality and exact termination

One iteration enlarges the search space by at most one direction. If the
current iterate has a nonzero residual, its new direction is outside that
space. This proves exact termination within the dimension even for consistent
positive semidefinite systems.
-/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient
open Chebyshev

variable {n : ℕ} (A B : Vec n →ₗ[ℝ] Vec n) (r : Vec n)

/-- Span of B r, (BA) B r, ..., (BA)ᵏ⁻¹ B r, given iteratively. -/
def krylov : ℕ → Submodule ℝ (Vec n)
  | 0 => ⊥
  | k+1 => let S := krylov k
           extend (S ⊔ S.map (B.comp A)) (B r)

theorem increasing (k : ℕ) : krylov A B r k ≤ krylov A B r (k+1) := by
  rw [krylov]
  exact le_sup_left.trans (included _ _)

theorem residual_mem (k : ℕ) : B r ∈ krylov A B r (k+1) := by
  rw [krylov]
  exact added _ _

theorem image_mem {k : ℕ} {v : Vec n} (hv : v ∈ krylov A B r k) :
    B (A v) ∈ krylov A B r (k+1) := by
  rw [krylov]
  exact included _ _ (Submodule.mem_sup_right ⟨v,hv,rfl⟩)

variable {A B} {b x z : Vec n} {s : State ℝ (Vec n)} {m M : ℝ}

private theorem next_space {k : ℕ} (sol : A z = b)
    (i : Invariant A B s (krylov A B (b - A x) k) z)
    (dx : s.x - x ∈ krylov A B (b - A x) k) :
    krylov A B (b - A x) (k+1) =
      extend (krylov A B (b - A x) k) (direction B s) := by
  let S := krylov A B (b - A x) k
  let U := krylov A B (b - A x) (k+1)
  let T := extend S (direction B s)
  have eq : B (b - A x) = B s.r + B (A (s.x - x)) := by
    rw [← i.residual, ← map_add, ← map_add, sub_add_sub_cancel, map_sub A, sol]
  apply le_antisymm
  · have reach := T.add_mem i.residual_image (i.image _ dx)
    rw [← eq] at reach
    change extend _ _ ≤ T
    apply sup_le
    · apply sup_le (included S _)
      rintro _ ⟨v,hv,rfl⟩
      exact i.image _ hv
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr reach)
  · have hv := residual_mem A B (b - A x) k
    rw [eq] at hv
    have hr : B s.r ∈ U := by simpa using U.sub_mem hv (image_mem A B _ dx)
    have hc := increasing A B _ k i.correction
    have hp : direction B s ∈ U := by simpa using U.add_mem hc hr
    exact sup_le (increasing _ _ _ _) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp))

variable (h : Spectrum A B m M) (sol : A z = b)
include h sol

theorem valid (x : Vec n) (k : ℕ) :
    let s := iterate dotProduct A B b x k
    let S := krylov A B (b - A x) k
    Invariant A B s S z ∧ s.x - x ∈ S := by
  induction k with
  | zero =>
    simp only [iterate_zero, krylov, sub_self]
    refine ⟨⟨by rw [map_sub, sol], ?_, ?_, ?_, ?_⟩, Submodule.zero_mem _⟩
    · simp
    · simp
    · simp [direction]
    · simp
  | succ k ih =>
    obtain ⟨i,dx⟩ := ih
    rw [iterate_succ, next_space sol i dx]
    refine ⟨i.next h, ?_⟩
    let s := iterate dotProduct A B b x k
    let S := extend (krylov A B (b - A x) k) (direction B s)
    change s.x + rate A B s • direction B s - x ∈ S
    rw [add_sub_right_comm]
    exact S.add_mem (included _ _ dx) (S.smul_mem _ (added _ _))

theorem optimal (x : Vec n) (k : ℕ) {y : Vec n}
    (hy : y - x ∈ krylov A B (b - A x) k) :
    energy A ((iterate dotProduct A B b x k).x - z) ≤ energy A (y - z) := by
  obtain ⟨i,dx⟩ := valid h sol x k
  let s := iterate dotProduct A B b x k
  have mem : y - s.x ∈ krylov A B (b - A x) k := by
    simpa [s] using (krylov A B (b - A x) k).sub_mem hy dx
  have orth : dotProduct (A (s.x - z)) (y - s.x) = 0 := by
    rw [← neg_sub z, map_neg, i.residual, neg_dotProduct, i.orth _ mem, neg_zero]
  change energy A (s.x - z) ≤ _
  rw [← sub_add_sub_cancel y s.x z]
  simp only [energy, map_add, add_dotProduct, dotProduct_add, h.symm (y-s.x) (s.x-z),
    orth, add_zero, zero_add]
  exact le_add_of_nonneg_left (h.nonneg _)

private theorem growth (x : Vec n) (k : ℕ) (hr : (iterate dotProduct A B b x k).r ≠ 0) :
    Module.finrank ℝ (krylov A B (b - A x) k) <
      Module.finrank ℝ (krylov A B (b - A x) (k+1)) := by
  obtain ⟨i,dx⟩ := valid h sol x k
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (increasing _ _ _ _) ?_
  rw [next_space sol i dx]
  intro le
  apply hr
  rw [← i.gain_zero h, ← i.projected]
  exact i.orth _ (le (added _ _))

private theorem dimension (x : Vec n) (k : ℕ) (hr : (iterate dotProduct A B b x k).r ≠ 0) :
    k ≤ Module.finrank ℝ (krylov A B (b - A x) k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let s := iterate dotProduct A B b x k
    have prev : s.r ≠ 0 := by
      intro eq
      apply hr
      rw [iterate_succ]
      change s.r - rate A B s • A (direction B s) = 0
      simp [rate, gain, eq]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (growth h sol x k prev))

omit h in
private theorem krylov_range (B : Vec n →ₗ[ℝ] Vec n) (x : Vec n) (k : ℕ) :
    krylov A B (b - A x) k ≤ LinearMap.range (B.comp A) := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rw [krylov]
    apply sup_le
    · apply sup_le ih
      rintro _ ⟨v,_,rfl⟩
      exact ⟨v,rfl⟩
    · apply Submodule.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      exact ⟨z - x, by rw [LinearMap.comp_apply, map_sub, sol]⟩

/-- Exact termination by the rank of the preconditioned operator. -/
theorem exact_of_rank (x : Vec n) {k : ℕ} (hk : Module.finrank ℝ (LinearMap.range (B.comp A)) ≤ k) :
    A (iterate dotProduct A B b x k).x = b := by
  have zero : (iterate dotProduct A B b x k).r = 0 := by
    by_contra hr
    have rank := Submodule.finrank_mono (krylov_range sol B x (k+1))
    exact (lt_of_le_of_lt (hk.trans (dimension h sol x k hr)) (growth h sol x k hr)).not_ge rank
  have eq := (valid h sol x k).1.residual
  rw [map_sub, sol, zero, sub_eq_zero] at eq
  exact eq.symm

/-- Every consistent system is solved exactly by n passes. If the residual
vanishes earlier the subsequent updates leave the answer unchanged. -/
theorem exact_solution (x : Vec n) {k : ℕ} (hk : n ≤ k) :
    A (iterate dotProduct A B b x k).x = b := by
  apply exact_of_rank h sol
  apply le_trans _ hk
  simpa [Vec] using Submodule.finrank_le (LinearMap.range (B.comp A))

end MatrixAlgorithms.ConjugateGradient
