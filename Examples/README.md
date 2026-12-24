# Worked examples

Each file imports one public operation. Run `lake build Examples` or open a
single proof after building its dependencies.

* [A correlation SDP](SDP.lean) proves an upper bound from rational witnesses and runs the same check on an optimized point.
* [A product solver](Composition.lean) combines three operator prices into an execution bound for Richardson iteration.
* [Alternating corrections](Alternating.lean) builds a solver with two preconditioners, proves its paired error estimate and counts instructions through halt.
* [A forward and transpose pair](Queries.lean) proves the adjoint identity and a routing guarantee for two answers from one online execution.
* [Batch routing](Congestion.lean) uses a single congestion approximator for any finite batch of demands and bounds the total load on each edge.
* [Sparse multiplication](Sparse.lean) sums duplicate entries and checks the instruction bound through halt.
* [Freivalds](Freivalds.lean) verifies that a correct product passes even with a fixed bit string.
* [Laplacian](Laplacian.lean) specializes the solver error and proves a size guarantee for the separate low-degree factorization.

[Regression suites](../Tests/README.md) · [Reading guide](../docs/NAVIGATION.md)
