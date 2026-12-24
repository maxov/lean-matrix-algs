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
    Solvers --> Graph
    Graph --> Laplacian
    Numerics --> Laplacian
    Matrix --> Discrepancy
    Numerics --> Discrepancy
    Common --> Cut
    Laplacian --> Cut
    Solvers --> SDP
```

| Subject guide | Modules | Direct prerequisites |
|---|---:|---|
| [Foundations](../Foundations/README.md) | 85 | None |
| [Computation](../Computation/README.md) | 275 | Foundations |
| [Algorithms.Streams](../Algorithms/Streams/README.md) | 7 | Computation |
| [Algorithms.Structures](../Algorithms/Structures/README.md) | 91 | Foundations, Computation |
| [Algorithms.Numerics](../Algorithms/Numerics/README.md) | 12 | Foundations, Computation |
| [Algorithms.Matrix](../Algorithms/Matrix/README.md) | 351 | Foundations, Computation, Algorithms.Streams, Algorithms.Structures |
| [Algorithms.Solvers](../Algorithms/Solvers/README.md) | 155 | Foundations, Computation, Algorithms.Matrix |
| [Algorithms.Graph](../Algorithms/Graph/README.md) | 753 | Foundations, Computation, Algorithms.Streams, Algorithms.Structures, Algorithms.Matrix, Algorithms.Solvers |
| [Algorithms.Laplacian](../Algorithms/Laplacian/README.md) | 381 | Foundations, Computation, Algorithms.Numerics, Algorithms.Matrix, Algorithms.Solvers, Algorithms.Graph |
| [Algorithms.Cut.Common](../Algorithms/Cut/Common/README.md) | 4 | None |
| [Applications.Discrepancy](../Applications/Discrepancy/README.md) | 206 | Computation, Algorithms.Numerics, Algorithms.Matrix |
| [Applications.Cut](../Applications/Cut/README.md) | 485 | Foundations, Computation, Algorithms.Numerics, Algorithms.Matrix, Algorithms.Solvers, Algorithms.Graph, Algorithms.Laplacian, Algorithms.Cut.Common |
| [Applications.SDP](../Applications/SDP/README.md) | 16 | Algorithms.Solvers |

[Independent mathematics](THEORY.md) · [Interfaces](DEPENDENCIES.md) · [Regenerate this page](NAVIGATION.md#regeneration)
