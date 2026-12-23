# Foundations

Start with a proof that makes no assumptions about how a computation runs.
`import Foundations` collects the prerequisites shared by the
subjects. The [theory audit](../Audit.lean) checks the entire import closure.

## Source map

| Question | Read | Next application |
|---|---|---|
| Will the loop stop, and what does it charge? | [Recursion](Recursion/) and the [decreasing rank](Recursion/TailRec.lean) | [Lift the fold to a program](../Computation/Program/Recursion.lean) |
| What happens if a trial is repeated? | [Probability](Probability/), [conditioning](Probability/Conditional.lean) and [rejection](Probability/Rejection.lean) | [Online expectation](../Computation/Random/Online/Expectation.lean) |
| How do we draw from a law chosen by the current state? | [Adaptive laws](Probability/Adaptive.lean) and [trajectory checks](Probability/Trajectory.lean) | [Adaptive solver schedule](../Applications/Cut/Uniform/Solver/Schedule.lean) |
| How can a finite tape represent a continuous source? | [Finite observations](Probability/Observation.lean) | [Rounded walk inputs](../Applications/Cut/Uniform/Trials/Theory/Finite.lean) |
| How can independent coordinates be sampled efficiently? | [Product observations](Probability/ProductObservation.lean), [inverse sampling](Probability/InverseCDF.lean) and [quantization](Probability/Quantized.lean) | [Scalar search](../Computation/Random/Sampling/Inverse/Search.lean) |
| How accurately can field operations evaluate a CDF? | [Approximation](Approximation/) covers [integrated series](Approximation/Primitive.lean), [arctangent](Approximation/Arctan.lean) and [Gaussian integrals](Approximation/Gaussian.lean) | [Compiled CDFs](../Algorithms/Numerics/Approximation/CDF.lean) |
| How do we handle a stopping certificate? | [Optimization](Optimization/) covers multiplicative weights and early termination. | [Fair flows](../Algorithms/Graph/FairFlow/) |
| How can we maintain disjoint sets? | [Union by size](Sequence/DisjointSets.lean) bounds parent depth by the logarithm of component size. | [Forest operations](../Algorithms/Structures/Traversal/UnionFind.lean) |
| How can a scan number selected elements? | [Prefix counts](Sequence/Rank.lean) give a bijection in any physical order. | [Rank scan](../Algorithms/Structures/Traversal/Rank.lean) |
| How can we update an ordered path? | [Sequence](Sequence/) covers weighted trees, indices and traversal. | [Machine operations](../Algorithms/Structures/Sequence/) |
| How many bits can a fraction need? | [Arithmetic](Arithmetic/) and [fraction growth](Arithmetic/Fraction.lean) | [Division examples](../Tests/Bits/Fractions.lean) |

A decreasing rank bounds the number of iterations. A potential also accounts
for different prices at different states. In a randomized loop a bound on
one draw only composes when its hypotheses still hold after earlier draws.
Compare `reuse_counterexample` with `conditional_union`.

```lean
import Foundations
#check RAMLib.TailRec.amortized
#check RAMLib.Random.reuse_counterexample
#check RAMLib.Random.conditional_union
#check BitComplexity.Fraction.growth_bits
```

[Next chapter · Machine models](../Computation/README.md) · [All chapters](../README.md#library-guides)
