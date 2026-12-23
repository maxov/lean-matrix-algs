import Algorithms.Foundations.Probability.Adaptive
import Algorithms.Laplacian.Elimination.Theory.Incidence.Risk

/-! Package the exact distribution on solver inputs for adaptive clients.
Statistics can inspect the entire supply, including intermediate tickets. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms Finset
variable {n m M r : ℕ} (B : Bins)

theorem average_add {q : ℕ} {v : Fin q → Fin (n+1)} {a : Store (n+1)}
    (hq : q ≤ n+1) (le : a.edges.length ≤ M) (f g : Supply (n+1) M → ℝ) :
    average B v hq a le (fun w => f w + g w) =
      average B v hq a le f + average B v hq a le g := by
  induction q generalizing a f g with
  | zero => rfl
  | succ q ih =>
    rw [average,average,average,← add_div,← sum_add_distrib]
    refine congrArg (· / _) (sum_congr rfl fun i _ => ?_)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_add,ih]

def drawLaw (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r) :
    SC.DrawLaw (Supply (n+1) ((m+n)*r)) where
  mean := trial B G d pos hr
  mono h := average_mono B _ _ h
  add f g := average_add B _ _ f g
  const c := (trial_law B G d pos hr (fun _ => c)).trans (run_const ..)

end GraphAlgorithms.Elim.Incidence
