import Algorithms.Laplacian.Sparsification.Theory.Driver
import Foundations.Probability.InverseCDF

/-!
# Sampling edges with bounded randomness

For each of k draws use one independent block of ⌈log₂(2mkK)⌉ bits.
The left endpoint of a grid cell is sufficient. Only the analysis
compares this procedure to the ideal law of independent weighted draws.
-/
namespace GraphAlgorithms.Graph.Sparsification
open MatrixAlgorithms Finset GraphAlgorithms.Elim Resistance RAMLib.Random
noncomputable section
variable {n m k K Y r : ℕ} {G : Graph n m} {ε : ℝ}

def drawBits (m k K : ℕ) := Nat.clog 2 (2*m*k*K)

private theorem rounding (m k : ℕ) (hk : 0 < K) :
    (k:ℝ) * (m * (2 / (↑(2^drawBits m k K : ℕ) : ℝ))) ≤ 1 / K := by
  have le : 2*(m:ℝ)*k*K ≤ ↑(2^drawBits m k K : ℕ) := by
    exact_mod_cast Nat.le_pow_clog Nat.one_lt_two (2*m*k*K)
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact le_trans (by apply le_of_eq; ring) le

theorem draw_bound (hm : 0 < m) (hk : 0 < K) (p : Vec m) (nn : ∀ e, 0 ≤ p e)
    (total : ∑ e, p e = 1) (f : (Fin k → Fin m) → ℝ)
    (lo : ∀ w, 0 ≤ f w) (hi : ∀ w, f w ≤ 1) :
    mean (fun x : Fin k → Bits (drawBits m k K) =>
      f (InverseCDF.draw hm (cumulative p) ∘ binary _ ∘ x)) ≤ Batch.law p k f + 1 / K := by
  let b := drawBits m k K
  have hit := InverseCDF.covers hm (Nat.two_pow_pos b) nn total (le_refl (0:ℝ))
    (f := cumulative p) (fun _ _ _ => by simp)
  have run := (hit.batch (d := k) (by positivity)).test f lo hi
  rw [mul_zero, zero_add] at run
  refine le_trans ?_ (run.trans (add_le_add_right (rounding m k hk) _))
  exact le_of_eq (mean_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) (binary b)) fun x => rfl)

private theorem nonempty {p : Vec m} (pos : 0 < ∑ i, p i) : 0 < m := by
  by_contra! bad
  obtain rfl := Nat.eq_zero_of_le_zero bad
  simp at pos

def finiteDraws (G : Graph n m) (y : Fin r → Vec n) (k K : ℕ) (ε : ℝ) : ℝ :=
  if h : 0 < ∑ e, score G.inUnits y e then
    mean (fun x : Fin k → Bits (drawBits m k K) =>
      let w := InverseCDF.draw (nonempty h) (cumulative (mass G.inUnits y)) ∘ binary _ ∘ x
      miss (G.Sparsifies (sample G _ (mass_nn G.inUnits y) w) k ε))
  else 1

theorem finiteDraws_le (G : Graph n m) (y : Fin r → Vec n) (k : ℕ) (hk : 0 < K) (ε : ℝ) :
    finiteDraws G y k K ε ≤ restored G y k ε + 1/K := by
  unfold finiteDraws restored
  split
  · next pos =>
    exact draw_bound (nonempty pos) hk _ (mass_nn G.inUnits y)
      (by simp only [mass, ← sum_div, div_self pos.ne']) _
      (fun _ => by unfold miss; split <;> norm_num) (fun _ => by unfold miss; split <;> norm_num)
  next _ =>
    exact le_add_of_nonneg_right (by positivity)

def gridTrial (G : Graph n m) (K Y : ℕ) (ε : ℝ) (z : Store (n+1)) :=
  mean fun σ : Fin (probes m K) → Fin m → Bool =>
    finiteDraws G (table G z 2 (1/2) σ) (draws n m K Y) K ε

def gridRisk (G : Graph n m) (K Y : ℕ) (ε : ℝ) :=
  Elim.run (active n) (lapStart G.inUnits _ (logCopies_pos n K)) (gridTrial G K Y ε)

theorem gridTrial_le (G : Graph n m) (hk : 0 < K) (Y : ℕ) (ε : ℝ) (z : Store (n+1)) :
    gridTrial G K Y ε z ≤ trial G K Y ε z + 1/K := by
  unfold trial
  rw [← mean_const (α := Fin (probes m K) → Fin m → Bool) (1/(K:ℝ)), ← mean_add]
  exact mean_mono fun σ => finiteDraws_le G _ _ hk ε

/-- The factor still uses its elimination law. All sketch and edge draws
are bounded fair-bit blocks, even for arbitrarily skewed positive weights. -/
theorem sparsify_grid (h : G.PositiveConnected) (hn : 1 < n) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ Y) : gridRisk G K Y ε ≤ 4 / K := by
  rw [show (4:ℝ)/K = 3/K + 1/K by ring]
  refine le_trans ?_ (add_le_add (sparsify h hn hk he small inv) (le_refl _))
  unfold risk
  rw [← run_const (active n) (lapStart G.inUnits _ (logCopies_pos n K)) (1/(K:ℝ)), ← run_add]
  apply run_mono
  exact fun z _ => gridTrial_le G hk Y ε z

private theorem draws_one (G : Graph n m) (y : Fin r → Vec n) (k K : ℕ) (ε : ℝ) :
    finiteDraws G y k K ε ≤ 1 := by
  unfold finiteDraws
  split
  · refine le_trans (mean_mono (g := fun _ => 1) ?_) (mean_const _).le
    intro x
    simp only [miss]
    split <;> norm_num
  exact le_rfl

/-- All random choices use bounded bit blocks. Factor sampling, draw and
scan overruns, projection failure, edge concentration and rounding are all
charged against the same failure probability. -/
theorem sparsify_bits (h : G.PositiveConnected) (hn : 1 < n) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ Y) :
    Accelerated.bounded G.inUnits K (gridTrial G K Y ε) ≤ 7 / K := by
  rw [show (7:ℝ)/K = 4/K + (2/K+1/K) by ring]
  refine Accelerated.reuse_bits G.inUnits hk (gridTrial G K Y ε) (by positivity) ?_ ?_
  · intro z
    unfold gridTrial
    exact le_trans (mean_mono (g := fun _ => 1) (fun _ => draws_one ..)) (mean_const _).le
  intro z ok
  exact (gridTrial_le G hk Y ε z).trans
    (add_le_add (after_factor h hn hk he small inv z ok) le_rfl)

end
end GraphAlgorithms.Graph.Sparsification
