# Machine-independent mathematics

Import a theorem directly or use one subject below. `lake build AlgorithmMath`
checks all subjects together. The [audit](../Audit.lean) rejects dependencies
on implementation libraries, CSLib machine semantics and Mathlib Turing machines.

```lean
import AlgorithmMath.Matrix.Solver.Convergence
open MatrixAlgorithms

#check richardson
#check Richardson.convergence
```

See [a proof with diagonal data](../AlgorithmTests/Matrix/Solver/Convergence.lean)
and the [separate program](../LinearSolvers/Plans/Richardson.lean).

## Source map

| Import | Namespace | Topics |
|---|---|---|
| [AlgorithmMath.Foundations](Foundations.lean) | `RAMLib` | [Recursion and finite probability](Foundations/) |
| [AlgorithmMath.Matrix](Matrix.lean) | `MatrixAlgorithms` | [Vector laws, representations, elimination, convergence and verification](Matrix/) |
| [AlgorithmMath.Graph](Graph.lean) | `GraphAlgorithms` | [Weighted graphs, cuts, electrical identities, elimination and sampling](Graph/) |
| [AlgorithmMath.Bits](Bits.lean) | `BitComplexity` | [Bit lengths, fractions and signed products](Bits/) |
| [AlgorithmMath.Discrepancy](Discrepancy.lean) | `MatrixDiscrepancy` | [Signing, curvature, rational search and progress](Discrepancy/) |
| [AlgorithmMath.UniformCut](UniformCut.lean) | `UniformCut` | [Pricing walks, sweep and conditional estimates](UniformCut/) |
| [AlgorithmMath.NonuniformCut](NonuniformCut.lean) | `SC` | [SDP relaxation, rational factorization, embedding and rounding](NonuniformCut/) |

The [topic index](../docs/TOPICS.md#focused-mathematics) gives smaller imports
and states each result's hypotheses. A mathematical work estimate can depend on
a supplied price. See the [application guides](../README.md#library-guides)
for actual machine executions.
