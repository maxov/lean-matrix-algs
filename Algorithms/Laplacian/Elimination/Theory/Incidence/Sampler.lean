import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Shifted

/-! Two sources of shifted-system solver tickets with the same
joint guarantee for accuracy and work. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms MatrixAlgorithms.SparseFactor

inductive Sampler where
  | exactBins (bins : Bins)
  | binary

namespace Sampler
variable {n m k : ℕ} (B : Sampler) (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)

def law (k : ℕ) : SC.DrawLaw (Supply (n+1) ((m+n)*logCopies n k)) :=
  match B with
  | .exactBins bins => drawLaw bins G d pos (logCopies_pos n k)
  | .binary => Discrete.shiftedLaw G d pos (logCopies_pos n k) k

theorem joint (hk : 0 < k) (event : Supply (n+1) ((m+n)*logCopies n k) → Prop)
    (success : ∀ w, Accurate (system G d) (outcome G d pos (logCopies_pos n k) w) →
      (outcome G d pos (logCopies_pos n k) w).draws ≤ drawLimit n m (logCopies n k) k → event w) :
    (B.law G d pos k).mean (fun w => SC.miss (event w)) ≤ 3 / (k:ℝ) := by
  cases B with
  | binary => exact Discrete.shifted_trial G d pos _ hk le_rfl event success
  | exactBins bins =>
    exact (joint_failure G bins pos _ hk le_rfl event success).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))

def Fast (k : ℕ) (w : Supply (n+1) ((m+n)*logCopies n k)) :=
  let hr := logCopies_pos n k
  Discrete.ShiftedGood G d (logCopies n k) k
    (outcome G d pos hr w, scans w Fin.succ (Nat.le_succ n) (Elim.setup G d pos _ hr)
      (split_size (Schur.grounded G d (fun i => (pos i).le)) _ hr))

theorem fast_iff (x : Discrete.Words n m (logCopies n k) k
    (Discrete.alphabet n m (logCopies n k) k)) :
    Fast G d pos k (Discrete.tickets G d pos (logCopies_pos n k) (k := k) x) ↔
      Discrete.ShiftedGood G d (logCopies n k) k
        (Discrete.path (RAMLib.Random.stream x) Fin.succ
          (Elim.setup G d pos _ (logCopies_pos n k))) := by
  dsimp only [Fast]
  rw [Discrete.outcome_tickets,Discrete.tickets,Discrete.scans_supply _ (Fin.succ_injective n)]

theorem fast (hk : 0 < k) (event : Supply (n+1) ((m+n)*logCopies n k) → Prop)
    (success : ∀ w, Fast G d pos k w → event w) :
    (B.law G d pos k).mean (fun w => SC.miss (event w)) ≤ 4 / (k:ℝ) := by
  have hr := logCopies_pos n k
  cases B with
  | binary =>
    exact Discrete.shifted_fast G d pos hr hk le_rfl
      (fun x => event (Discrete.tickets G d pos hr (k := k) x))
      (fun x h => success _ ((fast_iff G d pos x).mpr h))
  | exactBins bins =>
    have size : (Elim.setup G d pos _ hr).edges.length ≤ (m+n)*logCopies n k :=
      split_size (Schur.grounded G d (fun i => (pos i).le)) _ hr
    refine le_trans (joint_scans bins rfl size hk (Accurate (system G d)) ?_ event
      (fun w h j s => success w ⟨h,j,s⟩)) (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    exact joint_failure G bins pos hr hk le_rfl _ (fun _ h j => ⟨h,j⟩)

end Sampler
end GraphAlgorithms.Elim.Incidence
