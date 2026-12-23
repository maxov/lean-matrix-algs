import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Trial
import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Supply
import Algorithms.Laplacian.Elimination.Theory.Incidence.Shifted
import Algorithms.Foundations.Probability.Observation

/-! A finite stream of uniform binary words for a shifted system.
Only the final store and the draw count enter the success criterion.
The error added by rounding is at most one inverse confidence unit. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence.Discrete
open MatrixAlgorithms MatrixAlgorithms.SparseFactor RAMLib.Random
variable {n m k r R : ℕ} [NeZero R] (G : Graph n m) (d : Vec n)
  (pos : ∀ i, 0 < d i) (hr : 0 < r)

def tickets (x : Words n m r k R) :=
  supply (stream x) ((m+n)*r) Fin.succ (Elim.setup G d pos r hr)

theorem outcome_tickets (x : Words n m r k R) :
    outcome G d pos hr (tickets G d pos hr x) =
      (path (stream x) Fin.succ (Elim.setup G d pos r hr)).1 :=
  follow_supply _ (Fin.succ_injective n) _ _

def shiftedLaw (k : ℕ) : SC.DrawLaw (Supply (n+1) ((m+n)*r)) :=
  .sampled (tickets G d pos hr (k := k) (R := alphabet n m r k))

theorem shifted_trial (hk : 0 < k) (copies : logCopies n k ≤ r)
    (event : Supply (n+1) ((m+n)*r) → Prop)
    (success : ∀ w, Accurate (system G d) (outcome G d pos hr w) →
      (outcome G d pos hr w).draws ≤ drawLimit n m r k → event w) :
    (shiftedLaw G d pos hr k).mean (fun w => SC.miss (event w)) ≤ 3 / (k:ℝ) := by
  let start := Elim.setup G d pos r hr
  have size : start.edges.length ≤ (m+n)*r := split_size (Schur.grounded G d (fun i => (pos i).le)) r hr
  let P (y : Result (n+1)) := Accurate (system G d) y.1 ∧ y.1.draws ≤ drawLimit n m r k
  have orig : ideal leftEndpoints Fin.succ (Nat.le_succ n) start size
      (fun y => failureIndicator (P y)) ≤ 2 / (k:ℝ) :=
    joint_failure G leftEndpoints pos hr hk copies
      (fun w => P (outcome G d pos hr w,0)) (fun _ h j => ⟨h,j⟩)
  refine (trial_from rfl size hk (enough n m r k) P (fun _ h => h.2) orig
    (fun x => event (tickets G d pos hr x)) ?_).trans_eq (by ring)
  intro x ok
  apply success
  · rw [outcome_tickets]; exact ok.1
  rw [outcome_tickets]; exact ok.2

def ShiftedGood (r k : ℕ) (y : Result (n+1)) :=
  Accurate (system G d) y.1 ∧ y.1.draws ≤ drawLimit n m r k ∧ y.2 ≤ 3 * drawLimit n m r k

theorem shifted_fast (hk : 0 < k) (copies : logCopies n k ≤ r)
    (event : Words n m r k (alphabet n m r k) → Prop)
    (success : ∀ x, ShiftedGood G d r k (path (stream x) Fin.succ (Elim.setup G d pos r hr)) →
      event x) :
    RAMLib.Random.mean (fun x => failureIndicator (event x)) ≤ 4 / (k:ℝ) := by
  let start := Elim.setup G d pos r hr
  have size : start.edges.length ≤ (m+n)*r :=
    split_size (Schur.grounded G d (fun i => (pos i).le)) r hr
  have orig : ideal leftEndpoints Fin.succ (Nat.le_succ n) start size
      (fun y => failureIndicator (ShiftedGood G d r k y)) ≤ 3 / (k:ℝ) := by
    apply joint_scans leftEndpoints rfl size hk (Accurate (system G d)) _
    · exact fun _ h j s => ⟨h,j,s⟩
    exact joint_failure G leftEndpoints pos hr hk copies _ (fun _ h j => ⟨h,j⟩)
  exact (trial_from rfl size hk (enough ..) (ShiftedGood G d r k) (fun _ h => h.2.1)
    orig event success).trans_eq (by ring)

end GraphAlgorithms.Elim.Incidence.Discrete
