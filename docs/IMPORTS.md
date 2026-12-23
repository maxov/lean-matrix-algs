# Subject dependencies

Arrows point from prerequisites to users. The diagram omits edges implied
by longer paths. The table includes every direct dependency and counts
each subject root.

```mermaid
flowchart LR
    Foundations --> Computation
    Computation --> Streams
    Computation --> Structures
    Computation --> Numerics
    Streams --> Matrix
    Structures --> Matrix
    Matrix --> Solvers
    Matrix --> Graph
    Graph --> Laplacian
    Numerics --> Laplacian
    Solvers --> Laplacian
    Matrix --> Discrepancy
    Numerics --> Discrepancy
    Common --> Cut
    Laplacian --> Cut
```

| Subject guide | Modules | Direct prerequisites |
|---|---:|---|
| [Foundations](../Foundations/README.md) | 85 | None |
| [Computation](../Computation/README.md) | 257 | Foundations |
| [Algorithms.Streams](../Algorithms/Streams/README.md) | 7 | Computation |
| [Algorithms.Structures](../Algorithms/Structures/README.md) | 91 | Foundations, Computation |
| [Algorithms.Numerics](../Algorithms/Numerics/README.md) | 12 | Foundations, Computation |
| [Algorithms.Matrix](../Algorithms/Matrix/README.md) | 322 | Foundations, Computation, Algorithms.Streams, Algorithms.Structures |
| [Algorithms.Solvers](../Algorithms/Solvers/README.md) | 70 | Foundations, Computation, Algorithms.Matrix |
| [Algorithms.Graph](../Algorithms/Graph/README.md) | 716 | Foundations, Computation, Algorithms.Streams, Algorithms.Structures, Algorithms.Matrix |
| [Algorithms.Laplacian](../Algorithms/Laplacian/README.md) | 318 | Foundations, Computation, Algorithms.Numerics, Algorithms.Matrix, Algorithms.Solvers, Algorithms.Graph |
| [Algorithms.Cut.Common](../Algorithms/Cut/Common/README.md) | 4 | None |
| [Applications.Discrepancy](../Applications/Discrepancy/README.md) | 206 | Computation, Algorithms.Numerics, Algorithms.Matrix |
| [Applications.Cut](../Applications/Cut/README.md) | 454 | Foundations, Computation, Algorithms.Numerics, Algorithms.Matrix, Algorithms.Graph, Algorithms.Laplacian, Algorithms.Cut.Common |

[Independent mathematics](THEORY.md) · [Interfaces](DEPENDENCIES.md) · [Regenerate this page](NAVIGATION.md#regeneration)
