# Semidefinite relaxations

Open `MatrixAlgorithms.SDP`. The [mathematical clients](Theory/) reduce
their problems to the [rational solver](../../Algorithms/Solvers/SDP/).
Each computes the needed bounds from the graph and tolerance.

* [MaxCut](Theory/MaxCut.lean) uses the PSD correlation relaxation with
  diagonal one. Each directed weight counts once. For an undirected edge
  put the full weight in one direction or half in each direction.
  The SDP objective plus the tolerance bounds every cut from above.
* [Lovász theta](Theory/Theta.lean) maximizes the sum of entries subject
  to trace one and zeros at graph edges. Either orientation can mark an
  edge. For zero vertices the value is zero.

Both return an exactly feasible rational matrix with additive objective
error. [Pattern](../../Algorithms/Solvers/SDP/Theory/Pattern.lean) implements a mask for fixed entries so
the lifted search has a quantitative interior.

The [binary clients](Binary/) compile the coefficient tables, solve the
SDP and reconstruct the output matrix. [Tests](../../Tests/SDP/Graph.lean)
exercise both problems.

## Boolean moments

[Moments](Theory/Moments/Solve.lean) takes squarefree sign monomials as
row labels. Equal products share a coordinate. The diagonal is one, and
setting all nonconstant moments to zero gives the identity after removal
of repeated labels. For m distinct rows the coefficient bound is
1 + m(m − 1). Every assignment is feasible. The optimum can exceed
the best assignment value.

The [binary implementation](Binary/Moments/Solve.lean) runs in polynomial
time for explicitly listed supports. For the full level k the number of
rows is the sum of the first k + 1 binomial coefficients in row n.
The polynomial time guarantee from n and the coefficient data holds for
each fixed k. [Tests](../../Tests/Bits/Moments.lean) include repeated and
empty supports.

## Implicit separation

[Uncertainty](Theory/Uncertainty.lean) maximizes a linear objective on
α‖x‖₁ + ‖Ax‖₁ ≤ 1 for a rectangular rational matrix and α > 0.
The [binary oracle](Binary/Uncertainty.lean) chooses the signs of x and
Ax at a query. This checks the worst of exponentially many inequalities
without listing them. The proof computes both radii and includes every query.
