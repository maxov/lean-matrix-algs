import Algorithms.Laplacian.Sparsification.Theory.Sampling
import Algorithms.Laplacian.Resistance.Theory.Simultaneous
import Foundations.Probability.Weighted

/-!
# From approximate resistances to a sampling law

Half-relative accuracy suffices for every target sparsification tolerance.
The probability of an edge is proportional to its conductance times the
estimated resistance. An empty distribution counts as a failure.
-/
namespace GraphAlgorithms.Graph.Sparsification
open MatrixAlgorithms Finset Resistance RAMLib.Random
noncomputable section
variable {n m k r : ℕ} {G : Graph n m} {t ε : ℝ}

/-- The signed solves are stored by row. Each score reads two columns. -/
def score (G : Graph n m) (y : Fin r → Vec n) (e : Fin m) :=
  G.weight e * estimate y (G.src e) (G.dst e)

theorem score_nn (G : Graph n m) (y : Fin r → Vec n) (e : Fin m) : 0 ≤ score G y e :=
  mul_nonneg (G.nonneg e) (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

def mass (G : Graph n m) (y : Fin r → Vec n) (e : Fin m) := score G y e / ∑ j, score G y j

theorem mass_nn (G : Graph n m) (y : Fin r → Vec n) (e : Fin m) : 0 ≤ mass G y e :=
  div_nonneg (score_nn G y e) (sum_nonneg fun i _ => score_nn G y i)

theorem mass_eq_width (G : Graph n m) (y : Fin r → Vec n) (pos : 0 < ∑ e, score G y e)
    (e : Fin m) :
    mass G y e = ((weighted (score G y) (score_nn G y) pos).bin e).width :=
  (weighted_width _ _ _ _).symm

def failure (G : Graph n m) (y : Fin r → Vec n) (k : ℕ) (ε : ℝ) : ℝ :=
  if 0 < ∑ e, score G y e then
    Batch.law (mass G y) k (fun w => miss (G.Sparsifies (sample G _ (mass_nn G y) w) k ε))
  else 1

/-- The rank factor comes from Foster's identity, independent of m. -/
theorem of_estimates (h : G.PositiveConnected) (hn : 1 < n) {y : Fin r → Vec n}
    (good : ∀ e, |estimate y (G.src e) (G.dst e) - value h (G.src e) (G.dst e)| ≤
      1/2 * value h (G.src e) (G.dst e))
    (ht : 0 < t) (he : 0 < ε) (small : ε ≤ 1/2)
    (size : 48*t*((n:ℝ)-1) ≤ ε^2 * k) :
    failure G y k ε ≤ 2 * m / Real.exp t := by
  let L := fun e => G.weight e * value h (G.src e) (G.dst e)
  have rank : (1:ℝ) < n := by exact_mod_cast hn
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by
    rw [hk, Nat.cast_zero, mul_zero] at size
    exact (show 0 < 48*t*((n:ℝ)-1) by positivity).not_ge size
  have lower (e) : L e ≤ 2 * score G y e := by
    unfold score L
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (good e)).1 (G.nonneg e)]
  have upper (e) : score G y e ≤ 3/2 * L e := by
    unfold score L
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (good e)).2 (G.nonneg e)]
  have sum : ∑ e, L e = (n:ℝ)-1 := foster h (by omega)
  have pos : 0 < ∑ e, score G y e := by
    have lo := sum_le_sum (s := univ) fun e _ => lower e
    rw [sum, ← mul_sum] at lo
    linarith
  have hi := sum_le_sum (s := univ) fun e _ => upper e
  rw [← mul_sum, sum] at hi
  rw [failure, ite_eq_left pos]
  refine spectral h (mass_nn G y) (by simp only [mass, ← sum_div, div_self pos.ne'])
    ht he small hk ?_
  intro e
  rw [mass, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ pos]
  calc
    _ ≤ 16*t*(2 * score G y e) * (3/2 * ((n:ℝ)-1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (lower e) (by positivity)) hi pos.le
        (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (score_nn G y e)))
    _ = 48*t*((n:ℝ)-1) * score G y e := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right size (score_nn G y e)).trans_eq (by ring)

end
end GraphAlgorithms.Graph.Sparsification
