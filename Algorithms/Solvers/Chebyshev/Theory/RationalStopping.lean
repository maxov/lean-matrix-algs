import Algorithms.Solvers.Chebyshev.Theory.Stopping
import Algorithms.Solvers.Chebyshev.Theory.Rational

/-! Compute the exact Chebyshev stopping time on rational input. The loop
uses only two consecutive weights and one running power. The real index
in its termination argument is erased during compilation. -/
namespace MatrixAlgorithms.Chebyshev.Rational

structure Target where
  m : ℚ
  M : ℚ
  ε : ℚ
  pos : 0 < m
  ord : m ≤ M
  small : 0 < ε

namespace Target
variable (t : Target)

theorem positive : 0 < (t.m:ℝ) := by exact_mod_cast t.pos
theorem ordered : (t.m:ℝ) ≤ t.M := by exact_mod_cast t.ord
theorem tolerance : 0 < (t.ε:ℝ) := by exact_mod_cast t.small

noncomputable def index := stopIndex t.positive t.ordered t.tolerance

private theorem test {i : ℕ} {u d : ℚ} (hu : (u:ℝ) = weight (t.m:ℝ) (t.M:ℝ) i)
    (hd : (d:ℝ) = ((t.M:ℝ)-t.m)^i) :
    d ≤ t.ε * u ↔ ((t.M:ℝ)-t.m)^i ≤ t.ε * weight (t.m:ℝ) (t.M:ℝ) i := by
  rw [← hu,← hd]
  norm_cast

private def search (i : ℕ) (u v d : ℚ)
    (hu : (u:ℝ) = weight (t.m:ℝ) (t.M:ℝ) i)
    (hv : (v:ℝ) = weight (t.m:ℝ) (t.M:ℝ) (i+1))
    (hd : (d:ℝ) = ((t.M:ℝ)-t.m)^i) (le : i ≤ t.index) : {j : ℕ // j = t.index} :=
  if done : d ≤ t.ε * u then
    ⟨i,le_antisymm le (le_of_not_gt fun h =>
      (before_stop t.positive t.ordered t.tolerance h).not_ge ((t.test hu hd).mp done))⟩
  else
    have lt : i < t.index := le.lt_of_ne fun eq => by
      apply done
      apply (t.test hu hd).mpr
      rw [eq]
      exact stopIndex_spec t.positive t.ordered t.tolerance
    search (i+1) v (2*(t.M+t.m)*v-(t.M-t.m)^2*u) (d*(t.M-t.m)) hv
      (by push_cast; rw [hu,hv,weight]) (by push_cast; rw [hd,pow_succ]) lt
termination_by t.index-i
decreasing_by omega

/-- First step count meeting the requested relative error. -/
def count := (t.search 0 1 (t.M+t.m) 1 (by simp [weight]) (by simp [weight])
  (by simp) (Nat.zero_le _)).val

theorem count_eq : t.count = stopIndex t.positive t.ordered t.tolerance :=
  (t.search 0 1 (t.M+t.m) 1 (by simp [weight]) (by simp [weight])
    (by simp) (Nat.zero_le _)).property

theorem count_le : t.count ≤ steps t.m t.M t.ε :=
  t.count_eq.le.trans (stopIndex_le _ _ _)

open RationalVector
variable {n : ℕ}

/-- Run a rational solver with no supplied iteration count. -/
def iterate (f g : Vector ℚ n → Vector ℚ n) (b x : Vector ℚ n) :=
  solve f g b x t.m t.M t.count

theorem approximate {f g : Vector ℚ n → Vector ℚ n} {A B : Vec n →ₗ[ℝ] Vec n}
    (hf : ∀ y, embed (f y) = A (embed y)) (hg : ∀ y, embed (g y) = B (embed y))
    (h : Spectrum A B t.m t.M) (b x : Vector ℚ n) {z : Vec n} (sol : A z = embed b) :
    Real.sqrt (energy A (embed (t.iterate f g b x) - z)) ≤
      t.ε * Real.sqrt (energy A (embed x-z)) := by
  rw [iterate,solve_embed hf hg,t.count_eq]
  exact h.stopped _ _ _ _ sol

end Target
end MatrixAlgorithms.Chebyshev.Rational
