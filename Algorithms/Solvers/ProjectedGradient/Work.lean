import Algorithms.Solvers.ProjectedGradient.Accuracy

/-!
# Using the box solver

Give a storage family, a problem and a bound on the cost of a query. The
mathematical hypotheses refer to the linear map and to the feasible set.
The two examples below have the same convergence proof.
-/
namespace MatrixAlgorithms.Projected
open Operator
noncomputable section
variable {w : ℕ}

theorem dense (z : Problem Dense.Mat) (fit : z.Fits rows w)
    (smooth : Box.Curvature z.a.mulVecLin z.L) (start : z.box.Feasible z.x) :
    z.SolvesWithin rows w (10*z.n+39 + z.count*(9*z.n^2+61*z.n+49)) := by
  rw [show 9*z.n^2+61*z.n+49 = z.n*(9*z.n+11)+7 + 50*z.n + 42 by ring]
  exact z.accurate rows fit smooth start (fun _ _ => le_rfl)

theorem sparse (z : Problem Entries) (fit : z.Fits triples w)
    (smooth : Box.Curvature z.a.2.matrix.mulVecLin z.L) (start : z.box.Feasible z.x) :
    z.SolvesWithin triples w (10*z.n+39 + z.count*(54*z.n+16*z.a.1+57)) := by
  rw [show 54*z.n+16*z.a.1+57 = 4*z.n+16*z.a.1+15 + 50*z.n + 42 by omega]
  exact z.accurate triples fit smooth start (fun _ _ => le_rfl)

theorem diagonal_box (z : Problem Diag) (fit : z.Fits diagonal w)
    (bounds : ∀ i, 0 ≤ z.a.values i ∧ z.a.values i ≤ z.L) (start : z.box.Feasible z.x) :
    z.SolvesWithin diagonal w (10*z.n+39 + z.count*(60*z.n+46)) := by
  rw [show 60*z.n+46 = 10*z.n+4 + 50*z.n + 42 by omega]
  exact z.accurate diagonal fit (Box.diagonal_curvature z.positive bounds) start (fun _ _ => le_rfl)

end
end MatrixAlgorithms.Projected
