# Reusable algorithms

Choose a mathematical theorem for an operation's meaning, a live call to
use its output in another program, or a through-halt theorem for a complete
execution. A live call states which inputs remain available and what
scratch the next operation can reuse.

| Library | Start here |
|---|---|
| [Streams](Streams/README.md) | Selection, record transforms and indexed writes |
| [Structures](Structures/README.md) | Balanced sequences, path operations, union-find and traversal |
| [Numerics](Numerics/README.md) | Approximation and reduced denominators |
| [Matrix](Matrix/README.md) | Vectors, sparse and dense matrices, operator plans, elimination and verification |
| [Solvers](Solvers/README.md) | Richardson iteration, preconditioning and projected gradient |
| [Graph](Graph/README.md) | Incidence operators, forests, flows and congestion approximators |
| [Laplacian](Laplacian/README.md) | Sampling, factorization and linear solves |
| [Cut.Common](Cut/Common/README.md) | Shared cut certificates and sweeps |

## Compose two operations

The [worked example](../Examples/Composition.lean) composes two operators
and gives the resulting plan to a solver. For a product of shape n by n,
the caller pays both individual query prices plus 7n + 60 for composition.
The action and price laws suffice even when the implementation is hidden.

For an operator that uses existing memory, start with
[Plan.correct](Matrix/Operator/Plan.lean) or [query_call](Matrix/Operator/Query.lean).
For a solver with encoded input, use [Solver.correction](Solvers/Richardson/Program.lean).
The [convergence theorem](Solvers/Richardson/Theory.lean) additionally
requires a contraction.

[Computation](../Computation/README.md) supplies representation and
execution lemmas. [Applications](../Applications/README.md) use these
algorithms as building blocks.
