# Worked examples

Each file imports one public operation. Run `lake build Examples` or open a
single proof after building its dependencies.

* [Sparse multiplication](Sparse.lean) sums duplicate entries and checks the instruction bound through halt.
* [Freivalds](Freivalds.lean) verifies that a correct product passes even with a fixed bit string.
* [Laplacian](Laplacian.lean) specializes the solver error and proves a size guarantee for the separate low-degree factorization.

[Regression suites](../Tests/README.md) · [Reading guide](../docs/NAVIGATION.md)
