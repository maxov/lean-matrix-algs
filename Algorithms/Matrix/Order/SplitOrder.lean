import Algorithms.Matrix.Order.Theory.Packed
import Algorithms.Matrix.Order.WeightedSplit

/-! The strict weighted split commutes with any permutation of its rows,
including when zero-weight keys lie exactly at the cutoff. -/
noncomputable section
namespace MatrixAlgorithms.Tournament
open Finset
variable {n : ℕ} {d : Vec n}

theorem splitMask_reindex {k : ℕ} (e : Fin k ≃ Fin n) (x : Vec n)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < ∑ i, d i) :
    splitMask (x ∘ e) (d ∘ e) = splitMask x d ∘ e := by
  have total (f : Fin n → ℝ) : (∑ i, f (e i)) = ∑ i, f i := Equiv.sum_comp e f
  have center : lower (x ∘ e) (d ∘ e) = lower x d := by
    unfold lower
    rw [show ∑ i, (d ∘ e) i = ∑ i, d i from total d]
    exact COO.quantile_transport univ e (fun _ => mem_univ _) total x d
      (fun i _ => nn i) (half_pos pos) (by linarith)
  have moment (a : ℝ) : score (x ∘ e) (d ∘ e) a = score x d a :=
    total fun i => contribution a (x i) (d i)
  unfold splitMask
  rw [center]
  dsimp only
  rw [moment]
  rfl

end MatrixAlgorithms.Tournament
