# Exact randomized RAM and Kyng–Sachdeva

This checklist tracks the work following the [finite word solver](DISCRETE_RANDOMNESS.md).
The goal is to recover the exact adaptive law of [SparseCholesky](https://arxiv.org/pdf/1605.02353#page=5)
with a fixed machine word width. The existing grid algorithm remains available.

## Verification checklist

- [x] Prove a reusable exact sampling rule with fixed-width digits, adaptive continuation costs and a finite truncation bound.
- [ ] Link the rule to Frontier random words and fair bits, including rejection, work, memory and termination.
- [ ] Implement exact uniform and nonnegative weighted samplers and verify an independent application.
- [ ] Implement the adaptive pivot and clique distribution on the RAM, with linear expected cost per live row.
- [ ] Verify exact factor construction, convergence and resource bounds.
- [ ] Provide a bounded, always-returning implementation with explicit error accounting.
- [ ] Verify parameter preparation, encoded input conventions and initialization.
- [ ] Connect sparse matrix nonzeros, parallel records, permutation and pseudoinverse formulations.
- [ ] Compare public execution theorems for 1.1, 1.2 and 3.1 with the paper.
- [ ] Export the APIs, add regression proofs and pass the full build, axiom audit, guides and kernel replay.

## Sampling design

A fresh digit refines the current interval. Ambiguity keeps the old prefix.
Restarting an ambiguous sample from scratch can bias its distribution.
At each finite depth, the total unresolved probability bounds the error
of filling unresolved leaves with any default. An exact computation and
a bounded computation therefore need separate guarantees.

[Radix](../AlgorithmMath/Foundations/Probability/Radix.lean) proves
prefix stability, the exact limiting law and an unresolved mass of at
most 2d/D for d bins and D cells. [Continuation](../AlgorithmMath/Foundations/Probability/Continuation.lean)
charges at most 4dC/D in expectation for further digits of any fixed
radix at least two, when each retry costs at most C. The continuation
can have a different payoff in every bin. The estimate is uniform in
the horizon. [Examples](../AlgorithmTests/Foundations/Radix.lean) check
a non-dyadic boundary and the price of repeated 8-bit draws.
