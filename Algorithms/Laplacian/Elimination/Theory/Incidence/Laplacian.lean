import Algorithms.Laplacian.Concentration.Theory.Singular
import Algorithms.Laplacian.Elimination.Theory.DrawTail

/-! Finite law of the supplied tickets for an unshifted solve. The work and
accuracy events refer to the same draws. -/
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms (Vec)
open GraphAlgorithms.Schur
noncomputable section
variable {n m r k : ℕ} (B : Bins) (G : Graph n m) (hr : 0 < r)

abbrev LapTape (n m r : ℕ) := Supply (n+1) ((m+n)*r)

def lapOutcome (u : LapTape n m r) :=
  outcomeNonneg G 0 (fun _ => le_rfl) hr u

def lapTrial (f : LapTape n m r → ℝ) :=
  average B Fin.succ (Nat.le_succ n) (lapStart G r hr)
    (split_size (grounded G 0 (fun _ => le_rfl)) r hr) f

theorem lap_path (u : LapTape n m r) :
    Path (active n) (lapStart G r hr) (lapOutcome G hr u) :=
  follow_path u (Fin.succ_injective n) (Nat.le_succ n)
    (split_size (grounded G 0 (fun _ => le_rfl)) r hr)

theorem lap_law (g : Store (n+1) → ℝ) :
    lapTrial B G hr (fun u => g (lapOutcome G hr u)) =
      Elim.run (active n) (lapStart G r hr) g :=
  average_eq B (Fin.succ_injective n) _ _ g

theorem lap_mean {f : LapTape n m r → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (cost : ∀ u, f u ≤ a + b * (lapOutcome G hr u).draws) :
    lapTrial B G hr f ≤ a + b * (2 * (m+n : ℕ) * (r:ℝ) * (1 + Nat.clog 2 n)) := by
  refine (average_le B (Fin.succ_injective n) _ _ f
    (fun z => a + b * z.draws) cost).trans ?_
  rw [affine]
  have bound := (expected_setup (grounded G 0 (fun _ => le_rfl)) r hr (active n)).1
  rw [active_card] at bound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bound hb)

theorem lap_factor_failure {ε : ℝ} (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (event : LapTape n m r → Prop)
    (success : ∀ u, Spectral G ε (lapOutcome G hr u) → event u) :
    lapTrial B G hr (fun u => failureIndicator (event u)) ≤ 1 / (k:ℝ) := by
  refine (average_le B (Fin.succ_injective n) _ _ _
    (fun z => failureIndicator (Spectral G ε z)) ?_).trans (lap_spectral G he half hr hk copies)
  intro u
  change failureIndicator (event u) ≤ failureIndicator (Spectral G ε (lapOutcome G hr u))
  unfold failureIndicator
  split_ifs <;> first | norm_num1; done | grind

theorem lap_joint {ε : ℝ} (he : 0 < ε) (half : ε ≤ 1/2) (hk : 0 < k)
    (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r)
    (event : LapTape n m r → Prop)
    (success : ∀ u, Spectral G ε (lapOutcome G hr u) →
      (lapOutcome G hr u).draws ≤ drawLimit n m r k → event u) :
    lapTrial B G hr (fun u => failureIndicator (event u)) ≤ 2 / (k:ℝ) := by
  let bad := fun z : Store (n+1) => failureIndicator (Spectral G ε z)
  let late := fun z : Store (n+1) => failureIndicator (z.draws ≤ drawLimit n m r k)
  refine (average_le B (Fin.succ_injective n) _ _ _ (fun z => bad z + late z) ?_).trans ?_
  · intro u
    let z := lapOutcome G hr u
    change failureIndicator (event u) ≤ bad z + late z
    have h : Spectral G ε z → z.draws ≤ drawLimit n m r k → event u := success u
    unfold bad late failureIndicator
    split_ifs <;> first | norm_num1; done | grind
  rw [run_add]
  exact (add_le_add (lap_spectral G he half hr hk copies)
    (draws_tail_nonneg G 0 (fun _ => le_rfl) hr hk)).trans_eq (by ring)

theorem half_copies (n k : ℕ) :
    16 * (4 * (levels n k : ℝ) / (1/2))^2 ≤ logCopies n k := by
  unfold logCopies
  push_cast
  exact le_of_eq (by ring)

end
end GraphAlgorithms.Elim.Incidence
