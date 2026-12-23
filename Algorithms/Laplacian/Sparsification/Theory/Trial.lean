import Algorithms.Laplacian.Sparsification.Theory.Estimates
import Algorithms.Laplacian.Resistance.Theory.Driver

/-!
# Sampling after a random sketch

Use the same table of r sign rows to estimate every edge. Conditional on
this table and its solved potentials, draw the edges independently from the
resulting masses. The estimator is asked for only half-relative accuracy.
-/
namespace GraphAlgorithms.Graph.Sparsification
open MatrixAlgorithms Finset Resistance RAMLib.Random GraphAlgorithms.Elim
noncomputable section
variable {n m k r K : ℕ} {G : Graph n m} {ε α : ℝ} {a : Vec m}

theorem failure_le_one (G : Graph n m) (y : Fin r → Vec n) (k : ℕ) (ε : ℝ) :
    failure G y k ε ≤ 1 := by
  unfold failure
  split
  · next pos =>
    have total : ∑ e, mass G y e = 1 := by
      simp only [mass, ← sum_div, div_self pos.ne']
    refine le_trans (b := ∑ w : Fin k → Fin m, ∏ j, mass G y (w j)) ?_ ?_
    · refine sum_le_sum fun w _ => mul_le_of_le_one_right
        (prod_nonneg fun _ _ => mass_nn G y _) ?_
      simp only [miss]
      split <;> norm_num
    rw [← Fintype.prod_sum (fun (_ : Fin k) e => mass G y e)]
    simp [total]
  exact le_rfl

/-- One logarithmic scale covers both the JL union bound and the dimension
factor in the matrix tail. K is the inverse failure probability per stage. -/
def probes (m K : ℕ) := Resistance.rows m K 2

theorem enough_probes (m : ℕ) (hk : 0 < K) :
    JL.rows m (1/2/4) (1/(K:ℝ)) ≤ probes m K :=
  enough_rows m hk (by norm_num) (by norm_num)

/-- The cap counts sampled records, without combining duplicates. -/
def draws (n m K Y : ℕ) := 48 * levels m K * (n-1) * Y^2

theorem enough_draws {Y : ℕ} (hn : 1 < n) (he : 0 < ε) (inv : 1/ε ≤ Y) :
    48*(levels m K:ℝ)*((n:ℝ)-1) ≤ ε^2 * draws n m K Y := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have one : (1:ℝ) ≤ (Y*ε)^2 :=
    one_le_pow₀ ((div_le_iff₀ he).mp inv)
  have step := mul_le_mul_of_nonneg_left one
    (show 0 ≤ 48*(levels m K:ℝ)*((n:ℝ)-1) by positivity)
  rw [draws, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  linarith only [step]

/-- Conditional on accurate solves for all inputs, using approximate
edge scales and reusing a single solver causes no extra union loss. -/
theorem sketch_bound (h : G.PositiveConnected) (hn : 1 < n)
    (hk : 0 < K) (he : 0 < ε) (small : ε ≤ 1/2) {Y : ℕ} (inv : 1/ε ≤ Y)
    (lower : ∀ e, (1-1/2/8)*G.weight e ≤ a e ^ 2)
    (upper : ∀ e, a e ^ 2 ≤ G.weight e)
    (precision : 16 * (m : ℝ) * α^2 ≤ (1/2)^2)
    (solve : Vec n → Vec n)
    (accurate : ∀ σ, G.Relative (signed G a σ) (solve (signed G a σ)) α) :
    mean (fun σ : Fin (probes m K) → Fin m → Bool =>
      failure G (fun i => solve (signed G a (σ i))) (draws n m K Y) ε) ≤ 2/(K:ℝ) := by
  have size : JL.rows (Fintype.card (Fin m)) (1/2/4) (1/(K:ℝ)) ≤ probes m K := by
    simpa only [Fintype.card_fin] using enough_probes m hk
  have jl := simultaneous h G.src G.dst (by norm_num) (by norm_num) (by positivity)
    size lower upper precision
  have prob : 2 * (m:ℝ) / Real.exp (levels m K) ≤ 1 / K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact levels_exp m K
  rw [show (2:ℝ)/K = 1/K + 1/K by ring]
  refine le_trans ?_ (add_le_add jl prob)
  unfold SC.risk SC.av
  rw [← mean_const (α := Fin (probes m K) → Fin m → Bool) (2 * (m:ℝ) / _), ← mean_add]
  apply mean_mono
  intro σ
  simp only [miss]
  split
  · next ok =>
    rw [zero_add]
    exact of_estimates h hn (ok _ (fun i => accurate (σ i)))
      (by exact_mod_cast levels_pos m K) he small (enough_draws hn he inv)
  exact (failure_le_one ..).trans (le_add_of_nonneg_right (by positivity))

end
end GraphAlgorithms.Graph.Sparsification
