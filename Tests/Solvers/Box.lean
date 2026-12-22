import Algorithms.Solvers.ProjectedGradient.Work

open MatrixAlgorithms MatrixAlgorithms.Operator MatrixAlgorithms.Projected

example (z : Problem Entries) {w : ℕ} (fit : z.Fits triples w)
    (smooth : Box.Curvature z.a.2.matrix.mulVecLin z.L) (start : z.box.Feasible z.x) :
    z.SolvesWithin triples w (10*z.n+39 + z.count*(54*z.n+16*z.a.1+57)) :=
  sparse z fit smooth start
