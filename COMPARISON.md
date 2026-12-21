# Frontier migration compared with 49da1e9

The starting commit had native Frontier kernels and a separate banked RAM implementation. The final Lean sources in `c2eaf4f` use [Frontier’s algebraic RAM](RAMLib/README.md) for exact arithmetic, its randomized WordRAM for fair bits, and [CSLib multitape machines](BitComplexity/README.md) for tape costs. The seven library targets contain no import of a retired machine.

[The migration ledger](MIGRATION.md#file-ledger) lists every starting module once, together with its phase and example declarations. The [proof and test log](MIGRATION.md#evidence-and-differences-from-the-baseline) records individual changes, including work that was still pending at intermediate commits. This comparison describes the resulting tree.

## Source inventory

Counts include root files and tests. Library counts are by path, so the original matrix and graph counts include their banked subtrees. The tools row includes the original standalone smoke runner.

| Area | Original files | Original lines | Final files | Final lines |
| --- | ---: | ---: | ---: | ---: |
| RAMLib | 9 | 634 | 49 | 4,309 |
| MatrixAlgorithms | 56 | 5,192 | 117 | 11,237 |
| GraphAlgorithms | 110 | 11,550 | 214 | 19,308 |
| UniformCut | 102 | 16,813 | 141 | 19,732 |
| NonuniformCut | 54 | 4,877 | 169 | 12,135 |
| Discrepancy | 64 | 8,899 | 218 | 17,737 |
| RealRAM | 51 | 6,095 | 0 | 0 |
| BitComplexity | 0 | 0 | 53 | 3,336 |
| Tools | 3 | 148 | 2 | 111 |
| **Total** | **449** | **54,208** | **963** | **87,905** |

Of 449 original files, 246 reached the old interpreter. Of the original paths, 185 are byte-for-byte unchanged, 73 changed and 191 disappeared. Those 191 are all 189 files under RealRAM and the two banked algorithm trees, plus `NonuniformCut.Banked` and `PhaseTwoSmoke`. There are 705 new paths, including mathematical results extracted from those trees. The net increase of 33,697 Lean lines includes the new implementations, memory and word proofs, application-specific correctness and complexity proofs, and regression tests. Counting paths alone overstates new mathematical content.

For reproducible counts use `git ls-tree -r --name-only REV` restricted to files ending in `.lean` and count newline bytes in each `git show REV:path`. With Git’s default rename detection, `git diff --shortstat 49da1e9 c2eaf4f -- '*.lean'` reports 49,545 insertions and 15,848 deletions.

## Verification framework

| Original family | Destination and reason |
| --- | --- |
| Machine, expression language, Hoare triples, cost records | Frontier supplies instructions, structured execution, weakest preconditions and assembly. [Realizes](RAMLib/GenericRAM/Realization.lean) relates a mathematical function to one of those executions. [Solves](RAMLib/GenericRAM/Composition.lean) supports relations with one answer across widths. There is no local RAM evaluator. |
| Layouts, frames, touches, read sets | [Exit frames](RAMLib/GenericRAM/Frame.lean), [store confinement](RAMLib/GenericRAM/Access.lean) and [read replay](RAMLib/GenericRAM/Footprint.lean) distinguish preserving a value, avoiding writes and avoiding dependence on memory. [Register embeddings](RAMLib/GenericRAM/Registers.lean) and [scratch allocation](RAMLib/Algebraic/Allocation.lean) replace separate private banks. |
| Counted loops, countdown, early exits, amortization | [Generic loop and fold rules](RAMLib/GenericRAM/Loop.lean) use Frontier potentials. [Scans](RAMLib/Algebraic/Scan.lean) specialize to checked words. [Numerical bounds](RAMLib/GenericRAM/Bounds.lean) keep the recurrence and polynomial width lemmas. |
| Service, reusable calls, histories | The old linear solve and top-vector declarations described problems. They supplied no algorithm. [Operator queries](MatrixKernels/Operator/Service.lean), [linked calls](LinearSolvers/Preconditioned/Loop.lean), [shifted solvers](GraphAlgorithms/Electrical/ShiftedSolver.lean) and [refinement](GraphAlgorithms/Solver/Work.lean) prove the relevant preparation, reuse and iteration results with explicit memory and query costs. |
| Flat machine, compiler, expression stacks, balance and transfer | The former $3T+1$ compared two deleted semantics. Programs now use finite registers, Frontier assembly, label bounds and charged halts. [Function export](RAMLib/Algebraic/Function.lean) uses Frontier’s uniform predicates, with the actual logarithmic factors in the time function. [Widening](RAMLib/Algebraic/Width.lean) applies to successful executions. |
| Random trees, draw opcode, random flat simulation | [Fair-bit generation](RAMLib/Sampling/Tape.lean), [block rejection](AlgorithmMath/Foundations/Probability/Rejection.lean) and [conditional probability bounds](AlgorithmMath/Foundations/Probability/Conditional.lean) use upstream randomized execution and probability. Algebraic consumers have explicit tape lengths, cursor and read costs. |
| Rational interpreter | The [step agreement](RAMLib/Rational/Step.lean) and [slice equivalence](RAMLib/Rational/Transfer.lean) relate rational and real instances of the same instruction set, including partial operations and identical instruction counts on rational inputs. |

The model now checks arithmetic, addresses and control labels at the execution width. Word subtraction requires a nonnegative result. Field division by zero faults. Programs that implement total division [test the denominator](RAMLib/Algebraic/Arithmetic.lean). A one-past pointer must fit whenever the program computes it. A supplied input must fit even when the work parameter counts only an accessed subset. The old two-component addresses and peak natural bounds therefore have no literal translation into a universal instruction multiplier.

## Selected instruction budgets

The middle column uses the original structured budgets before flat translation. The right column includes setup and halt unless marked as a block. These are proofs in different instruction sets. They should not be interpreted as hardware speedups. Dimensions are n and m, z counts stored entries, q counts edits, k is the iteration or trial cap and p is requested accuracy in bits. Write $h(x)=\lceil\log_2 x\rceil$ with $h(0)=0$.

| Computation | At 49da1e9 | Frontier |
| --- | --- | --- |
| [Gather and scatter](MatrixKernels/Indexed/GatherScatter.lean), m requests | $7m+3$, $11m+3$ | $9m+10$, $11m+12$ |
| [COO product](MatrixKernels/COO/MulVec.lean) | $5m+15z+6$ | $4m+16z+25$, including zeroing and duplicates |
| [Physical COO transpose](MatrixKernels/COO/Transpose.lean) | $18z+21$ | $21z+49$, retaining the input |
| [Dense transpose](MatrixKernels/RowMajor/Transpose.lean) | $17mn+6$ | $11mn+20$, retaining shape for empty tables |
| [Preconditioned iteration](LinearSolvers/Preconditioned/Work.lean) in addition to all operator calls | $3+k(21n+8)$ | $23+k(21n+23)$ |
| [In-place factor correction](LinearSolvers/Factor/Operator.lean) | $50q+10n+9$ | $34q+13n+26$ as a block, including guarded quotients |
| [Elimination.Inverse](MatrixKernels/Elimination/Inverse.lean) | $75n^3+22n^2+23n+9$ for a nonsingular input | $48n^3+23n^2+23n+36$, also returning zero on singular inputs |
| [Single solve](MatrixKernels/Elimination/SolveWork.lean) | $75n^3+43n^2+28n+18$ | $48n^3+37n^2+27n+41$, solution equation for invertible matrices |
| [Laplacian product](GraphAlgorithms/Edges/Laplacian.lean) | $5n+40m+9$ | $4n+38m+29$ |
| [Two-sided sweep](GraphAlgorithms/Sweep/Work.lean), $l=\lfloor\log_2 n\rfloor$ | $305n+60m+93nl+46$ | $107n+41m+19nl+61$, with sorting and strict gaps |
| [Exact Schur solve](SparsestCut/Uniform/Solver/Exact.lean) | $84n^3+122n^2+95n+96m+48$ | $24n^3+75n^2+63n+62m+117$, with consistency for singular Laplacians |
| [Supplied sparse factor](SparsestCut/Uniform/Solver/Sparse.lean) | $5n+8+4p(40n+40m+50q+26)$ | $4n+39+4p(58n+38m+34q+77)$ |
| [Residual verification](SparsestCut/Uniform/Solver/CheckResidual.lean) added to a solve | $30+32n+40m$ | $66+27n+38m$, including locating the threshold |
| [Rejection sampling](RAMLib/Sampling/Law.lean), $b=h(n)$ | $33+22b+k(14+18b)$ | $18+4b+u(7b+9)$ for u attempted blocks |
| [Freivalds](MatrixKernels/Freivalds/Law.lean) | $60(1+k(n^2+n+1))$ | $20+u(27n^2+51n+53)$ for u reached trials |
| [Rational dot](MatrixKernels/Rational/Dot.lean) | $12n+6$ | $9n+11$ on length-prefixed vectors |

The [matrix guide](MatrixKernels/README.md) covers the remaining vector, matrix, bilinear, rank and operator budgets. The [graph guide](GraphAlgorithms/README.md) covers incidence, degree, scoring, smoothing, electrical responses and solver costs. The original Frontier [energy](GraphAlgorithms/Energy/Work.lean) and [proper cut score](GraphAlgorithms/Cut/Score.lean) retain their through-halt bounds of $17m+12$ and $17m+6n+25$.

## Probability and research results

**Sampling and verification.** The [WordRAM supplier](RAMLib/Sampling/Tape.lean) uses at most $6N+7$ instructions and N one-bit queries. Generating a padded tape and consuming a prefix have separate costs. For a positive range size, rejection uses at most $2b$ bits in expectation and has failure probability at most $2^{-k}$. Freivalds uses exactly un bits on a path with u trials and accepts equal products on every tape. With unequal products the expected read bound is $2n$ and false acceptance has probability at most $2^{-k}$. These laws use fair bits. [Exact weighted sampling](GraphAlgorithms/Quantile/Law.lean) instead uses real tickets and a proved bin law.

**Graph elimination.** The [solver guide](SPARSE_SOLVER.md) traces the original grounding, pivot, variance, directional and stopped exponential proofs to the new row operations. [Construction](GraphAlgorithms/Sampled/Builder.lean) prices splitting, stale entries, ticket reads and packing the factor actually used by [the query](GraphAlgorithms/Sampled/Solve/Run.lean). The [checked solver](SparsestCut/Uniform/Solver/CheckedTrial.lean) also covers bad tapes and rejected outputs. With $1024(1+h(n)+h(k))^2$ copies and $H=1+h(n+m)+h(k)$, the expected bound is $O((n+m+1)H^3(H+p))$. The corresponding [joint accuracy and step event](SparsestCut/Uniform/Solver/NearLinearTrial.lean) has probability at least $1-2/k$. This assumes positive shifts and supplied exact-real tickets. Residual acceptance uses the stated graph, precision and norm hypotheses. A timeout and adaptive retries are separate from the per-trial result.

**Sparsification.** The original problem declaration set an edge cap and two-sided energy criterion. [Coalesce.sparsify](GraphAlgorithms/Coalesce/Work.lean) achieves equality of energies by merging parallel edges, with at most $\min(m,n(n-1)/2)$ remaining edges and quadratic workspace. This guarantee allows a complete graph to remain dense. The randomized sparse factor theorem concerns linear solves.

**UniformCut.** [The reference result](SparsestCut/Uniform/Reference/Policy.lean) retains both approximation inequalities against every valid competitor and counts timeout as failure. [Game.verified](SparsestCut/Uniform/Game/MeasuredWork.lean) connects the conditional controller's probability, path counts and actual Frontier calls on the same rounded tapes. [Owner construction](SparsestCut/Uniform/SparseTests/Owners/Work.lean), pricing, first qualifying sweep, median update and final comparison each have instruction bounds. [The dense route](SparsestCut/Uniform/Game/ExactWork.lean) additionally computes the walk iterates and probe solutions from the supplied rates. The original [measured work](AlgorithmMath/UniformCut/Complexity/Complete.lean) assumes efficient setup, routing and solver prices. The engine maps an arbitrary state to a plan. Its existence proof, real logarithms and square roots, continuous draws, inter-call placement and conditional retry law do not yield a single near-linear RAM program. See [exact input boundaries](SparsestCut/Uniform/README.md#execution-on-the-controllers-tapes).

**NonuniformCut.** [The edge-list gap theorem](AlgorithmMath/NonuniformCut/Relaxation/Graph.lean) and [rational reduction](AlgorithmMath/NonuniformCut/Reduction/EndToEnd.lean) are independent of machine representations. [The executed reduction](SparsestCut/Nonuniform/Supply/Reduction.lean) first checks for a free cut. On failure it requires the original certified SDP point. [BatchRAM.work](SparsestCut/Nonuniform/Batch/Work.lean) computes the full rounding function on the raw rational matrix, entry bound, weights and bit tape, including factorization, grid compression, trial scores and selection. Its $2000(U+1)^6$ budget uses [the stated size U](SparsestCut/Nonuniform/README.md) including the bit bound, trial count and tape length. The separate bit generator and rational execution yield success at least $1-2^{-t}$ for $2^{26}t$ trials. SDP optimization, a bound on the returned point in terms of graph size alone, and transfer between machines are excluded.

**Discrepancy.** [Signing.Existence](AlgorithmMath/Discrepancy/Signing/Existence.lean), [the rational signing theorem](AlgorithmMath/Discrepancy/Projector/Columns/Basic.lean) and [direction uniqueness](AlgorithmMath/Discrepancy/Direction/Unique.lean) are independent of the RAM. [Row packing](Discrepancy/Projector/Basis/Work.lean), [projection and column search](Discrepancy/Projector/Columns/Work.lean), [characteristic polynomial](Discrepancy/Gaussian/Interpolation/Work.lean), [dyadic scale](Discrepancy/Gaussian/Dyadic/Work.lean) and [Gaussian-rational inversion](Discrepancy/Gaussian/Inverse/Work.lean) start from their own raw data. [Input.round_calls](Discrepancy/Algorithm/RoundWork.lean) bounds actual direction, movement, freezing and selection calls along the signing trajectory by $700000029(B+1)^{70}$ for $B=18+4d+16n$. The original [step-count machine](AlgorithmMath/Discrepancy/Progress/StepCount.lean) allows an arbitrary trial generator and potential. Its counts cannot price the choice of certified supports and slopes, creation of weights, Jacobian and energy arrays, evaluation of potentials, routing between changing index sets or sign reconstruction. The theorem lists those call inputs explicitly. The [scope table](Discrepancy/README.md#what-is-timed) distinguishes these executions from the full mathematical signing guarantee.

## Specialized bit results

The [bit library](BitComplexity/README.md) is isolated from the arithmetic and research clients. No independent tape execution semantics survive. The following ingredients remain because their quantitative results depend on particular representations.

* [Signed streaming](BitComplexity/Streaming/TapeDot.lean) retains the subset bounds, injective input encoding, simultaneous edits and shift-and-add invariants. Each edit takes [two CSLib transitions](BitComplexity/Tape/StackStep.lean). Six work tapes halt with positive and negative accumulators in at most $146(n+1)(b+h(n+2))^2$ ticks. The result is their difference.
* [Fraction growth](AlgorithmMath/Bits/Arithmetic/Fraction.lean) tracks unreduced integer components, which a unit-cost field interface does not expose. Repeated squaring of two reaches $2^k+1$ numerator bits after k squarings.
* The original [prefix routing and scan log](BitComplexity/Wire/Basic.lean) describe the particular unary, three-work-tape compiler. Frontier’s generic Turing simulation requires scalar certificates and uses a different sparse store. It supplies no bound for this dictionary representation or this log. The [compiled CSLib machine](BitComplexity/Wire/Compiler/Machine.lean) charges the standard input and output transitions as well as the scans, adding $4|input|+2|output|+4$ ticks. [Wire.RAM.Transfer](BitComplexity/Wire/RAM/Transfer.lean) simulates successful assembled rational executions, including dispatch, jumps, final memory and halt. The machine receives no step bound or trace. The theorem does not specify behavior on source faults or divergence.
* [Two dot-product machines](BitComplexity/Dot/Time.lean) agree on the numerical answer from their respective raw inputs. The generic simulation pays for creating the indexed store and retrieving the result. Its structural bound need not be polynomial. The separate signed-stream bound does not include conversion to the wire representation.

## Project changes

The Lean version, dependency pins and Nix shell are unchanged. Lake now builds BitComplexity in place of RealRAM. The banked model descriptions, old phase tutorials, assignment and roadmap were removed. The [project guide](README.md), [author tutorial](RAMLib/README.md), library guides and [solver analysis](SPARSE_SOLVER.md) cover the surviving theorems and assumptions.

## Verification

The [documented commands](README.md#build-and-audit) passed on the final sources. Lake completed 9,197 jobs. [The audit](Audit.lean) checked 23,193 declarations, the import graph, coverage of every library source, and transitive independence from machine implementations for fifteen mathematical entry points. The six Lean snippets in the READMEs also elaborated separately with warnings treated as errors.

| Library | Kernel replay, including local imports |
| --- | ---: |
| RAMLib | 49 modules |
| MatrixAlgorithms | 142 modules |
| GraphAlgorithms | 298 modules |
| BitComplexity | 81 modules |
| Discrepancy | 285 modules |
| UniformCut | 398 modules |
| NonuniformCut | 231 modules |

Each [replay](Replay.lean) starts from the imported external libraries. Module counts overlap because different targets reuse the same proofs.
