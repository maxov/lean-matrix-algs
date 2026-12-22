import Algorithms.Machine.Randomness.Sampling.Prefix
import Algorithms.Machine.Randomness.Sampling.Weighted.Law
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

theorem early_one_third :
    Tendsto (fun b => (sample3.drawBits b).expectReal
      (fun a => if Partition.output a = some 1 then (1:ℝ) else 0)) atTop (𝓝 (1/3)) :=
  one_third.congr (fun b => (sample3.draw_mass b (some 1)).symm)

theorem meter_limit (b : ℕ) :
    (Meter.record (sample3.drawBits b) 0).expectReal (fun a => (a.2:ℝ)) ≤ 6 := by
  refine (sample3.expected_queries b).trans ?_
  rw [Partition.start,Fintype.card_fin,show Nat.clog 2 3 = 2 by decide]
  norm_num

theorem machine_zero (src : Words.Source) (w b : ℕ) (fit : Weighted.Fits 3 w b) :
    Weighted.probability src weights (by intro i; fin_cases i <;> norm_num [weights])
      (by rw [total]; norm_num) w b (some 0) = 0 := by
  rw [Weighted.law _ _ _ _ fit]
  exact zero_impossible b

/-- If all outcomes coincide, even a large cap makes no random request. -/
theorem singleton_stops (b : ℕ) :
    ((uniform (by decide : 0 < 1)).drawBits b).IsQueryBounded 0 := by
  let P := uniform (by decide : 0 < 1)
  suffices P.drawBits b = pure (.inl 0) from this ▸ (show (pure (.inl 0) :
    Cslib.ProbComp (Adaptive.Status Bool (Fin 1) b)).IsQueryBounded 0 from .pure _ _)
  induction b with
  | zero =>
    have cert : P.sample (b := 0) Fin.elim0 = some 0 := by
      apply (P.certified _ _).mpr
      refine ⟨?_,?_⟩
      · simp [P,uniform,point]
      simp [P,uniform,edge]
    change pure (P.adaptive.status (b := 0) Fin.elim0) = _
    have h : P.adaptive.check (b := 0) Fin.elim0 = some 0 := cert
    rw [Adaptive.status,h]
  | succ b ih =>
    unfold Partition.drawBits at ih ⊢
    rw [Adaptive.run,ih]
    rfl

end
end RAMLib.Random.Checks
