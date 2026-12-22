import Algorithms.Laplacian.Elimination.Theory.DrawTail
import Algorithms.Cut.Uniform.Solver.CheckedTrial

/-! One random tape suffices for every requested precision and right-hand
side. The failure event includes exceeding the measured step bound. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim.Incidence GraphAlgorithms.Elim MatrixAlgorithms.SparseFactor
variable {n m k r : ℕ} (G : GraphAlgorithms.Graph n m) {d : Vec n} {L D W C τ : ℝ}

def solveLimit (n m r k p : ℕ) :=
  let q := drawLimit n m r k
  Machine.fixed n m r + (rate ((m+n)*r) + 109) * q + queryTime n m q p

theorem bill_le (pos : ∀ i, 0 < d i) (hr : 0 < r) (p : ℕ)
    (w : Incidence.Supply (n+1) ((m+n)*r))
    (le : (Incidence.outcome G d pos hr w).draws ≤ drawLimit n m r k) :
    bill n m r p (Incidence.outcome G d pos hr w) ≤ solveLimit n m r k p := by
  have cost := Machine.budget_le (Incidence.outcome_path G d pos hr w)
  refine Nat.add_le_add (cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)) ?_
  exact Nat.add_le_add_right (Machine.cost_mono le ..) 1

theorem joint_failure (B : Incidence.Bins) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (hk : 0 < k) (copies : logCopies n k ≤ r)
    (event : Incidence.Supply (n+1) ((m+n)*r) → Prop)
    (success : ∀ w, Accurate (system G d) (Incidence.outcome G d pos hr w) →
      (Incidence.outcome G d pos hr w).draws ≤ drawLimit n m r k → event w) :
    Incidence.trial B G d pos hr (fun w => failureIndicator (event w)) ≤ 2 / (k:ℝ) := by
  let bad := fun z : Store (n+1) => failureIndicator (Accurate (system G d) z)
  let late := fun z : Store (n+1) => failureIndicator (z.draws ≤ drawLimit n m r k)
  refine (Incidence.average_le B (Fin.succ_injective n) _ _ _ (fun z => bad z + late z) ?_).trans ?_
  · intro w
    let z := Incidence.outcome G d pos hr w
    change failureIndicator (event w) ≤ bad z + late z
    have h : Accurate (system G d) z → z.draws ≤ drawLimit n m r k → event w := success w
    unfold bad late failureIndicator
    split_ifs <;> first | norm_num1; done | grind
  rw [run_add]
  exact (add_le_add (log_spectral G d pos hr hk copies) (draws_tail G d pos hr hk)).trans_eq
    (by ring)

/-- No independence between spectral accuracy and work is assumed. -/
theorem near_trial (B : Incidence.Bins) (box : SDD.Bounds d G.weight L D W) (hk : 0 < k) :
    Incidence.trial B G d box.pos (logCopies_pos n k)
      (fun w => failureIndicator (∀ p,
        Solves G d p (logCopies n k) (solveLimit n m (logCopies n k) k p) w)) ≤
          2 / (k:ℝ) := by
  apply joint_failure G B box.pos _ hk le_rfl
  intro w good le p
  exact solves_of_accurate G box _ p _ w good (bill_le G box.pos _ p w le)

/-- A charged residual test on the raw answer, for every sufficiently
precise request. The additional cost is 66 + 27n + 38m. -/
theorem checked_near_trial (B : Incidence.Bins) (box : SDD.Bounds d G.weight L D W)
    (edges : ∀ i, G.src i ≠ G.dst i) (hk : 0 < k) :
    Incidence.trial B G d box.pos (logCopies_pos n k) (fun w =>
      failureIndicator (∀ (p : ℕ) (C τ : ℝ), 0 ≤ C → 0 ≤ τ →
        ((2:ℝ)^p)⁻¹ ≤ SDD.tolerance (List.finRange m) L D W C τ →
        Checked G d p (logCopies n k) (solveLimit n m (logCopies n k) k p) C τ w)) ≤
          2 / (k:ℝ) := by
  refine (Incidence.failure_mono B G d box.pos (logCopies_pos n k) ?_).trans (near_trial G B box hk)
  intro w solves p C τ nn pos prec
  exact checked_of_solves G box edges nn pos prec (solves p)

end
end UniformCut.RAM
