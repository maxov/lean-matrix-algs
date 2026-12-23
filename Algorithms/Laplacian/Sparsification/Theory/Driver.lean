import Algorithms.Laplacian.Sparsification.Theory.Trial

/-!
# Sparsification using a single random factor

Normalize the graph once. A fixed factor answers all signed requests
by Chebyshev iteration. Draw edges in the normalized graph and return
their reweighted copies in the original units. The finite law imposes
no success or accuracy premise on an external solver.
-/
namespace GraphAlgorithms.Graph.Sparsification
open MatrixAlgorithms GraphAlgorithms.Elim.Accelerated
open Finset GraphAlgorithms.Elim Resistance RAMLib.Random
noncomputable section
variable {n m K Y k r : ℕ} {G : Graph n m} {ε : ℝ}

/-- The same draws and probabilities work before and after normalization. -/
theorem sample_inUnits (G : Graph n m) (μ : Vec m) (nn : ∀ e, 0 ≤ μ e) (w : Fin k → Fin m) :
    G.Sparsifies (sample G μ nn w) k ε ↔
      G.inUnits.Sparsifies (sample G.inUnits μ nn w) k ε := by
  have eq (x : Vec n) : (sample G.inUnits μ nn w).energy x =
      (sample G μ nn w).energy x / G.unitWeight := by
    rw [energy_eq, energy_eq, sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [sample, inUnits]
    ring
  simp only [Sparsifies, inUnits_energy, eq, ← mul_div_assoc,
    div_le_div_iff_of_pos_right G.unitWeight_pos]

/-- Use normalized scores for the draw and original weights for the output. -/
def restored (G : Graph n m) (y : Fin r → Vec n) (k : ℕ) (ε : ℝ) : ℝ :=
  if 0 < ∑ e, score G.inUnits y e then
    Batch.law (mass G.inUnits y) k
      (fun w => miss (G.Sparsifies (sample G _ (mass_nn G.inUnits y) w) k ε))
  else 1

theorem restored_eq (G : Graph n m) (y : Fin r → Vec n) (k : ℕ) (ε : ℝ) :
    restored G y k ε = failure G.inUnits y k ε := by
  simp only [restored, failure, sample_inUnits G]

def trial (G : Graph n m) (K Y : ℕ) (ε : ℝ) (z : Store (n+1)) :=
  mean fun σ : Fin (probes m K) → Fin m → Bool =>
    restored G (table G z 2 (1/2) σ) (draws n m K Y) ε

def risk (G : Graph n m) (K Y : ℕ) (ε : ℝ) :=
  Elim.run (active n) (lapStart G.inUnits _ (logCopies_pos n K)) (trial G K Y ε)

theorem after_factor (h : G.PositiveConnected) (hn : 1 < n) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ Y) (z : Store (n+1))
    (ok : ∀ p b, G.inUnits.Relative b (query G.inUnits z p b) ((1/2)^p)) :
    trial G K Y ε z ≤ 2/K := by
  simp only [trial, restored_eq]
  exact sketch_bound (a := coefficients G (1/2)) h.inUnits hn hk he small inv
    (fun e => (coefficients_bound G (by norm_num) e).1)
    (fun e => (coefficients_bound G (by norm_num) e).2)
    (precision m (by norm_num) (Y := 2) (by norm_num))
    (query G.inUnits z (bits m 2)) (fun _ => ok _ _)

/-- One failure allowance for each of the factor, the shared projection
and the independent sample. A failed or empty sampling law costs a full unit
on its path. The same factor is used for every right-hand side. -/
theorem sparsify (h : G.PositiveConnected) (hn : 1 < n) (hk : 0 < K)
    (he : 0 < ε) (small : ε ≤ 1/2) (inv : 1/ε ≤ Y) : risk G K Y ε ≤ 3 / K := by
  rw [show (3:ℝ)/K = 1/K + 2/K by ring]
  refine reuse G.inUnits hk (trial G K Y ε) (by positivity) ?_ ?_
  · intro z
    simp only [trial, restored_eq]
    rw [← mean_const (α := Fin (probes m K) → Fin m → Bool) 1]
    exact mean_mono fun _ => failure_le_one ..
  exact after_factor h hn hk he small inv

end
end GraphAlgorithms.Graph.Sparsification
