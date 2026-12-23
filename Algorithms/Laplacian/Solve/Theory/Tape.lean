import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Trial
import Algorithms.Laplacian.Solve.Theory.Accelerated
import Foundations.Probability.Dyadic

/-!
# Reusing a factor sampled with a bounded bit tape

Each pivot and quantile ticket comes from an independent block of bits.
The failure envelope includes exceeding either the draw or the scan budget.
The continuation sees one factor and may use it for any number of queries.
-/
namespace GraphAlgorithms.Elim.Accelerated
open Incidence RAMLib.Random MatrixAlgorithms
noncomputable section
variable {n m K : ℕ}

abbrev Tape (n m K : ℕ) :=
  Fin (Discrete.count n m (logCopies n K) K) → Bits (Discrete.bits n m (logCopies n K) K)

def sampled (G : Graph n m) (K : ℕ) (x : Tape n m K) :=
  Discrete.run (R := Discrete.alphabet n m (logCopies n K) K) G (logCopies_pos n K)
    (stream (binary _ ∘ x))

def fast (n m K : ℕ) (z : Discrete.Result (n+1)) : Prop :=
  z.1.draws ≤ drawLimit n m (logCopies n K) K ∧ z.2 ≤ 3*drawLimit n m (logCopies n K) K

def bounded (G : Graph n m) (K : ℕ) (f : Store (n+1) → ℝ) : ℝ := by
  classical
  exact mean fun x : Tape n m K =>
    let z := sampled G K x
    if fast n m K z then f z.1 else 1

theorem reuse_bits (G : Graph n m) (hk : 0 < K) (f : Store (n+1) → ℝ) {δ : ℝ}
    (nn : 0 ≤ δ) (one : ∀ z, f z ≤ 1)
    (good : ∀ z, (∀ p b, G.Relative b (query G z p b) ((1/2)^p)) → f z ≤ δ) :
    bounded G K f ≤ 4/K + δ := by
  let r := logCopies n K
  let event := fun x : Discrete.Words n m r K (Discrete.alphabet n m r K) =>
    Discrete.Good G r K (1/2) (Discrete.run G (logCopies_pos n K) (stream x))
  have fail := Discrete.trial G (logCopies_pos n K) (by norm_num : (0:ℝ) < 1/2)
    le_rfl hk (half_copies n K) (Discrete.enough ..) event (fun _ h => h)
  have bad : mean (fun x : Tape n m K =>
      failureIndicator (Discrete.Good G r K (1/2) (sampled G K x))) ≤ 4/K := by
    exact (mean_equiv (Equiv.arrowCongr (Equiv.refl _) (binary (Discrete.bits n m r K)))
      (g := fun x => failureIndicator (event x)) (fun _ => rfl)).le.trans fail
  refine le_trans ?_ (add_le_add bad (le_refl _))
  rw [← mean_const (α := Tape n m K) δ, ← mean_add]
  apply mean_mono
  intro x
  dsimp only
  rw [failureIndicator]
  by_cases ok : Discrete.Good G r K (1/2) (sampled G K x)
  · rw [ite_eq_left ok, zero_add, ite_eq_left (show fast n m K (sampled G K x) from ok.2)]
    exact good _ (accurate ok.1)
  rw [ite_eq_right ok]
  exact le_trans (by split; exact one _; exact le_rfl) (le_add_of_nonneg_right nn)

end
end GraphAlgorithms.Elim.Accelerated
