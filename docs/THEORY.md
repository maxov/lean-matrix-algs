# Machine-independent mathematics

Use `import Theory` for all mathematics. Import a theorem directly or use one subject below. `lake build Theory`
checks all subjects together. The [audit](../Audit.lean) rejects dependencies
on implementation libraries, CSLib machine semantics and Mathlib Turing machines.

```lean
import Algorithms.Solvers.Richardson.Theory
open MatrixAlgorithms

#check richardson
#check Richardson.convergence
```

See [a proof with diagonal data](../Tests/Solvers/Convergence.lean)
and the [separate program](../Algorithms/Solvers/Richardson/Program.lean).

## Source map

| Import | Namespace | Topics |
|---|---|---|
| [Foundations](../Foundations.lean) | `RAMLib`, `BitComplexity` | [Recursion, fractions and finite probability](../Foundations/) |
| [Algorithms.Matrix.Theory](../Algorithms/Matrix/Theory.lean) | `MatrixAlgorithms` | [Vector laws, representations, elimination and verification](../Algorithms/Matrix/) |
| [Algorithms.Solvers.Theory](../Algorithms/Solvers/Theory.lean) | `MatrixAlgorithms` | [Convergence and factorization](../Algorithms/Solvers/) |
| [Algorithms.Laplacian.Theory](../Algorithms/Laplacian/Theory.lean) | `GraphAlgorithms` | [Elimination, concentration and refinement](../Algorithms/Laplacian/) |
| [Algorithms.Graph.Theory](../Algorithms/Graph/Theory.lean) | `GraphAlgorithms` | [Weighted graphs, cuts and electrical identities](../Algorithms/Graph/) |
| [Algorithms.Matrix.DotProduct.Theory](../Algorithms/Matrix/DotProduct/Theory.lean) | `BitComplexity` | [Bit lengths and signed products](../Algorithms/Matrix/DotProduct/Theory/) |
| [Applications.Discrepancy.Theory](../Applications/Discrepancy/Theory.lean) | `MatrixDiscrepancy` | [Signing, curvature, rational search and progress](../Applications/Discrepancy/) |
| [Applications.SDP.Theory](../Applications/SDP/Theory.lean) | `MatrixAlgorithms.SDP` | [Graph relaxations, moments and implicit separation](../Applications/SDP/) |
| [Applications.Cut.Uniform.Theory](../Applications/Cut/Uniform/Theory.lean) | `UniformCut` | [Pricing walks, sweep and conditional estimates](../Applications/Cut/Uniform/) |
| [Applications.Cut.Nonuniform.Theory](../Applications/Cut/Nonuniform/Theory.lean) | `SC` | [SDP relaxation, rational factorization, embedding and rounding](../Applications/Cut/Nonuniform/) |

The [topic index](TOPICS.md#focused-mathematics) gives smaller imports
and states each result's hypotheses. A mathematical work estimate can depend on
a supplied price. See the [application guides](../README.md#library-guides)
for actual machine executions.
