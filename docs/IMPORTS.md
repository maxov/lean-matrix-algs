# Subject dependencies

An arrow points from a prerequisite to its user. The diagram omits edges
already implied by a longer path. The table lists every direct dependency
and counts modules including each subject root.

```mermaid
flowchart LR
    Foundations --> Machine
    Machine --> Matrix
    Matrix --> Solvers
    Matrix --> Graph
    Graph --> Laplacian
    Solvers --> Laplacian
    Matrix --> Discrepancy
    Laplacian --> Cut
```

| Subject guide | Modules | Direct prerequisites |
|---|---:|---|
| [Foundations](../Algorithms/Foundations/README.md) | 63 | None |
| [Machine](../Algorithms/Machine/README.md) | 272 | Foundations |
| [Matrix](../Algorithms/Matrix/README.md) | 292 | Foundations, Machine |
| [Solvers](../Algorithms/Solvers/README.md) | 32 | Machine, Matrix |
| [Graph](../Algorithms/Graph/README.md) | 567 | Foundations, Machine, Matrix |
| [Laplacian](../Algorithms/Laplacian/README.md) | 268 | Foundations, Machine, Matrix, Solvers, Graph |
| [Discrepancy](../Algorithms/Discrepancy/README.md) | 206 | Machine, Matrix |
| [Cut](../Algorithms/Cut/README.md) | 308 | Foundations, Machine, Matrix, Graph, Laplacian |

[Independent mathematics](THEORY.md) · [Interfaces](DEPENDENCIES.md) · [Regenerate this page](NAVIGATION.md#regeneration)
