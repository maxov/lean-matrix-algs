import Algorithms.Laplacian.Elimination.Theory.DrawTail
import Algorithms.Laplacian.Elimination.Theory.Incidence.Risk

/-! Joint work and spectral guarantees for a positive diagonal shift. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
variable {n m k r : ℕ} (G : Graph n m) {d : Vec n}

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

end GraphAlgorithms.Elim.Incidence
