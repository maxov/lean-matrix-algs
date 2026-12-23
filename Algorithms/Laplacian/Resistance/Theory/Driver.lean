import Algorithms.Laplacian.Resistance.Theory.Units
import Algorithms.Laplacian.Resistance.Theory.Simultaneous
import Algorithms.Laplacian.Solve.Theory.Tape

/-!
# Approximate effective resistances on a connected graph

The output of the solves is a table with one column per vertex. Read two
columns to answer a query. The same event covers all queries. The graph
is normalized before factorization and each answer is returned in the
original units. K and Y bound inverse failure and inverse accuracy.
-/
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated
noncomputable section
variable {n m K Y : ℕ} {G : Graph n m} {ε : ℝ}

/-- Number of rows to protect q fixed pairs. -/
def rows (q K Y : ℕ) := 128 * levels q K * Y^2

theorem enough_rows (q : ℕ) (hk : 0 < K) (he : 0 < ε) (inv : 1/ε ≤ Y) :
    JL.rows q (ε/4) (1/(K:ℝ)) ≤ rows q K Y := by
  have yp : (0:ℝ) < Y := lt_of_lt_of_le (by positivity) inv
  have hp := levels_pos q K
  rw [JL.rows, max_le_iff]
  constructor
  · have : 0 < Y := by exact_mod_cast yp
    exact Nat.succ_le_of_lt (by unfold rows; positivity)
  apply Nat.ceil_le.mpr
  have le : Real.log (2 * (q:ℝ) / (1/K)) ≤ levels q K := by
    rcases Nat.eq_zero_or_pos q with rfl | pos
    · simp
    rw [one_div, div_inv_eq_mul]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr (levels_exp q K)
  have one : (1:ℝ) ≤ (Y*ε)^2 := one_le_pow₀ ((div_le_iff₀ he).mp inv)
  have step := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) (levels q K))
  rw [div_le_iff₀ (by positivity : 0 < (ε/4)^2), rows]
  push_cast
  linarith only [step, le]

def bits (m Y : ℕ) := 2 + Nat.clog 2 m + Nat.clog 2 Y

theorem precision (m : ℕ) (he : 0 < ε) (inv : 1/ε ≤ Y) :
    16 * (m:ℝ) * ((1/2)^bits m Y)^2 ≤ ε^2 := by
  have h : (m:ℝ) ≤ 2 ^ Nat.clog 2 m := by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two m
  have one : (1:ℝ) ≤ 2 ^ Nat.clog 2 m := one_le_pow₀ (by norm_num)
  have hy : (Y:ℝ) ≤ 2 ^ Nat.clog 2 Y := by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two Y
  have scale : (1:ℝ) ≤ (2 ^ Nat.clog 2 Y * ε)^2 :=
    one_le_pow₀ ((div_le_iff₀ he).mp (inv.trans hy))
  have step := mul_le_mul (show (m:ℝ) ≤ (2 ^ Nat.clog 2 m)^2 by nlinarith) scale
    zero_le_one (sq_nonneg _)
  rw [bits, div_pow, one_pow, pow_add, pow_add]
  field_simp
  linarith only [step]

def table (G : Graph n m) (z : Store (n+1)) (Y : ℕ) (ε : ℝ)
    {r : ℕ} (σ : Fin r → Fin m → Bool) : Fin r → Vec n :=
  fun i => query G.inUnits z (bits m Y) (signed G.inUnits (coefficients G ε) (σ i))

def failure (h : G.PositiveConnected) (K Y : ℕ) (ε : ℝ) (z : Store (n+1)) :=
  SC.risk (fun σ : Fin (rows (n^2) K Y) → Fin m → Bool =>
    ∀ u v, |estimate (table G z Y ε σ) u v / G.unitWeight - value h u v| ≤ ε * value h u v)

private theorem risk_one {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    SC.risk P ≤ 1 := by
  refine le_trans (SC.av_mono (g := fun _ : Ω => 1) ?_) (SC.av_const _).le
  intro σ
  simp only [SC.miss]
  split <;> norm_num

theorem after_factor (h : G.PositiveConnected) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y) (z : Store (n+1))
    (good : ∀ p b, G.inUnits.Relative b (query G.inUnits z p b) ((1/2)^p)) :
    failure h K Y ε z ≤ 1/K := by
  have size : JL.rows (Fintype.card (Fin n × Fin n)) (ε/4) (1/(K:ℝ)) ≤ rows (n^2) K Y := by
    rw [Fintype.card_prod, Fintype.card_fin, ←sq]
    exact enough_rows _ hk he inv
  have jl := simultaneous (a := coefficients G ε) (α := (1/2)^bits m Y)
    (r := rows (n^2) K Y) (Q := Fin n × Fin n) h.inUnits Prod.fst Prod.snd he small
    (by positivity) size (fun e => (coefficients_bound G he e).1)
    (fun e => (coefficients_bound G he e).2) (precision m he inv)
  unfold failure
  refine le_trans (SC.risk_mono ?_) jl
  intro σ ok u v
  exact rescale_estimate h u v (ok (table G z Y ε σ) (fun _ => good _ _) (u,v))

/-- Sample one spectral factor, then one sign table. No solve accuracy,
condition number or weight-ratio hypothesis is needed for this finite law. -/
theorem estimate_all (h : G.PositiveConnected) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y) :
    Elim.run (active n) (lapStart G.inUnits _ (logCopies_pos n K))
      (failure h K Y ε) ≤ 2 / K := by
  rw [show (2:ℝ)/K = 1/K + 1/K by ring]
  refine reuse G.inUnits hk (failure h K Y ε) (by positivity) ?_ ?_
  · exact fun z => risk_one _
  exact after_factor h hk he small inv

/-- Include the bit-tape approximation, draw budget and scan budget of
the sampled factor in the same event as all pair estimates. -/
theorem estimate_bits (h : G.PositiveConnected) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y) :
    bounded G.inUnits K (failure h K Y ε) ≤ 5 / K := by
  rw [show (5:ℝ)/K = 4/K + 1/K by ring]
  exact reuse_bits G.inUnits hk _ (by positivity) (fun _ => risk_one _)
    (after_factor h hk he small inv)

end
end GraphAlgorithms.Graph.Resistance
