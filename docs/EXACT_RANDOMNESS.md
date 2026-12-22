# Exact randomized RAM and Kyng–Sachdeva

This checklist tracks the work following the [finite word solver](DISCRETE_RANDOMNESS.md).
The goal is to recover the exact adaptive law of [SparseCholesky](https://arxiv.org/pdf/1605.02353#page=5)
with a fixed machine word width. The existing grid algorithm remains available.

## Verification checklist

- [x] Prove a reusable exact sampling rule with fixed-width digits, adaptive continuation costs and a finite truncation bound.
- [x] Implement exact uniform sampling on an interleaved flat program and verify its public execution contract.
- [x] Verify an independent algorithm using the new execution contract.
- [ ] Link the rule to Frontier random words and fair bits, including rejection, work, memory and termination.
- [ ] Implement exact nonnegative weighted sampling.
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

## Clocked execution

[Online.run](../RAMLib/Randomized/Run.lean) advances one abstract state
or calls the existing one-word Frontier generator through halt. Each
request pays for the generator and a register transfer. The driver stops
before starting an unaffordable request. A failed step consumes the rest
of the clock. [Accounting](../RAMLib/Randomized/Accounting.lean) bounds
the actual metered random calls on each path, including stopped paths.

[AverageTime.terminates](../RAMLib/Randomized/Limit.lean) proves almost-sure
termination from a uniform expected time bound over these clocks. It also
gives a cutoff estimate and an exact-law rule using complementary tests.
[Bound](../RAMLib/Randomized/Bound.lean) and [Refine](../RAMLib/Randomized/Refine.lean)
let a continuation proof cover mean time, digit counts, terminal payoffs
and missed deadlines. The deadline mode can charge an unresolved first
word as a failure, while the cost proof follows arbitrarily many retries.

[Flat](../RAMLib/Randomized/Flat.lean) interleaves Frontier instructions
with calls to the independent digit generator. [Assembly](../RAMLib/Randomized/Assembly.lean)
embeds structured deterministic proofs at any program offset.

[Contract](../RAMLib/Randomized/Contract.lean) relates a concrete result to
a mathematical outcome. It yields almost-sure termination, exact limiting
expectations, uniform bounds on the mean clock and metered queries, and
a separate deadline theorem. Every completed output has a witness. A
valid fallback therefore gives a total bounded implementation.

[Uniform](../RAMLib/Randomized/Uniform.lean) accepts the largest initial
segment of the digit range whose cardinality is divisible by the live
range d. With R ≥ 2d it uses at most two digits in expectation and misses
a one-attempt deadline with probability at most d/R. Its [regression](../AlgorithmTests/Foundations/Online.lean)
checks probability 1/3 with three-bit digits from either source.

[SampleTrace](../MatrixKernels/RowMajor/SampleTrace.lean) estimates the
trace of a nonempty dense matrix by drawing one diagonal index i and
returning n times A[i,i]. Its contract includes preservation of memory
and at most two digits in expectation. The limiting expectation of the
actual machine value is the trace, including for signed entries.
