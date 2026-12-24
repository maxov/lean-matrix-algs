# Graph semidefinite programs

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
error. [Gram](Theory/Gram.lean) implements a mask for fixed entries so
the lifted search has a quantitative interior.

The [binary clients](Binary/) compile the coefficient tables, solve the
SDP and reconstruct the output matrix. [Tests](../../Tests/SDP/Graph.lean)
exercise both problems.
