import AlgorithmMath.Foundations.Probability.Weighted
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! A non-dyadic probability, a zero weight and an exhausted prefix. -/
namespace RAMLib.Random.Checks
open Filter Topology
noncomputable section

def weights : Fin 3 → ℝ := ![0,1,2]

theorem total : ∑ i, weights i = 3 := by norm_num [Fin.sum_univ_three,weights]

def sample3 := weighted weights (by intro i; fin_cases i <;> norm_num [weights])
  (by rw [total]; norm_num)

theorem one_third :
    Tendsto (fun b => mass (sample3.sample (b := b)) (some 1)) atTop (𝓝 (1/3)) := by
  have h := sample3.exact_law 1
  rw [sample3,weighted_width,total] at h
  exact h

theorem zero_impossible (b : ℕ) : mass (sample3.sample (b := b)) (some 0) = 0 := by
  rw [Partition.sampler_law]
  have h := (sample3.exact_bounds (Nat.two_pow_pos b) 0).1
  rw [sample3,weighted_width,total] at h
  exact le_antisymm (by simpa [weights,sample3] using h) (mass_nonneg _ _)

theorem exhausted : (uniform (by decide : 0 < 3)).certify (1 : Fin 4) = none := by
  have e : (uniform (by decide : 0 < 3)).draw (1 : Fin 4) = 0 := by
    apply Fin.ext
    change ⌊point (1 : Fin 4) * (3:ℕ)⌋₊ = 0
    norm_num [point]
  rw [Partition.certify,e]
  norm_num [uniform,edge]

end
end RAMLib.Random.Checks
