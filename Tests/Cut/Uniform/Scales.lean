import Applications.Cut.Uniform.Rounding.Counters
import Applications.Cut.Uniform.Rounding.Scales
import Applications.Cut.Uniform.Solver.Occupation

/-! Sharp boundaries for schedule parameters and occupation updates. -/
noncomputable section
namespace UniformCut.Checks
open RealCut RAMLib.Approximation

example : iters (List.finRange 2) = 1 := by rw [RAM.Counters.iters_eq]; decide
example : iters (List.finRange 16) = 2 := by rw [RAM.Counters.iters_eq]; decide
example : iters (List.finRange 17) = 3 := by rw [RAM.Counters.iters_eq]; decide

example : fuel 8 = 4 := by
  have hi : (8:ℝ) < 2^fuel 8 :=
    Nat.find_spec (pow_unbounded_of_one_lt 8 (show (1:ℝ) < 2 by norm_num))
  apply le_antisymm
  · exact Nat.find_min' _ (by norm_num : (8:ℝ) < 2^4)
  by_contra! lt
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show fuel 8 ≤ 3 by omega)
  norm_num at e
  exact (not_lt_of_ge e) hi

example : Root.lower (1/4) 2 = 1/2 := by norm_num [Root.lower,Root.refineAt,Root.half]
example : Root.lower 0 2 = 0 := by norm_num [Root.lower,Root.refineAt,Root.half]
example : Root.lower 1 2 = 3/4 := by norm_num [Root.lower,Root.refineAt,Root.half]

example (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    RAM.RateLoop.rootTime n (Conditioning.solverBits p 13) ≤ 4000*n*p :=
  RAM.RateLoop.rootTime_le hn hp

end UniformCut.Checks
