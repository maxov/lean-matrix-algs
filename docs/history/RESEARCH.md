# Verified algorithm research

Integration lives on `codex/verified-research-dec23` from `f5ddb11`. Start with
[architecture](../../docs/ARCHITECTURE.md), [workflow](../../CONTRIBUTING.md) and the
[topic index](../../docs/TOPICS.md). The theorems count exact-real RAM instructions.
Word bounds cover discrete data and addresses. Real arithmetic is exact.
Randomized guarantees count faults and missed deadlines as failures.
Use 0 < ε ≤ 1 for the graph and projection results and 0 < δ < 1 for
nonvacuous user-selected failure budgets.

## Results and dependencies

1. **Accelerated solves.** [Chebyshev](../../Algorithms/Solvers/README.md#preconditioned-chebyshev-iteration)
   takes stored operators A and B with mA ≤ ABA ≤ MA, m > 0, A symmetric
   PSD and ABA symmetric. At most ⌈√(M/m) log(2/ε)/2⌉₊ passes suffice for
   relative energy error ε, including singular consistent systems. The guide
   documents a zero denominator in [Koutis–Miller–Peng §9](https://arxiv.org/pdf/1003.2958v3#page=15).
   [Conjugate gradient](../../Algorithms/Solvers/README.md#preconditioned-conjugate-gradient)
   proves Krylov optimality and termination by rank. Its sparse program solves
   consistent symmetric PSD systems in n passes. The [recursive solver](../../Algorithms/Laplacian/Schur/Machine/Solve.lean)
   constructs its own preconditioner for dense network matrices. Halving and
   materialization take cubic time. Outer work takes at most ⌈log(2/ε)⌉₊
   quadratic passes. Peak space is quadratic at every prefix.
2. **Approximate maximum flow.** [Both programs](../../docs/CONGESTION.md#approximate-maximum-flow)
   read the undirected graph, two distinct terminals and ε. They build the
   congestion hierarchy, repair a feasible flow and return all original edge
   values and a separating cut of capacity at most (1+ε) times the flow value.
   This includes optimum zero. The [accelerated solve](../../Algorithms/Graph/MaxFlow/Accelerated/Complexity.lean)
   replaces quadratic inverse accuracy by linear up to logs after common graph
   costs. Its certificate concerns the aggregate gap. The [game proof](../../Algorithms/Solvers/BoxSimplex/Theory/Oracle.lean)
   resolves the differing auxiliary updates in [Jambulapati–Tian Algorithms 3 and 4](https://arxiv.org/pdf/2303.15627v2#page=15).
   [Peak space](../../Algorithms/Graph/MaxFlow/Accelerated/Space.lean) is bounded by
   the deadline plus one and by a polynomial in graph size and capacity spread.
3. **Randomized linear algebra.** [JL](../../Algorithms/Matrix/README.md#random-sign-projections)
   computes k from ε and δ, projects m points in dimension n and preserves all
   squared distances after scaling. It uses at most nk bits and nk+mk+15
   changed cells. The [resistance sketch](../../Algorithms/Laplacian/Resistance/Peak.lean)
   reuses one factor on connected positive support. Each [pair query](../../Algorithms/Laplacian/Resistance/Resident.lean)
   takes at most 12r+20 instructions for r rows, with no writes or new bits.
   The [Spielman–Srivastava](https://arxiv.org/abs/0803.0929) sampling program
   [General.automatic](../../Algorithms/Laplacian/Sparsification/Automatic.lean)
   handles disconnected and empty inputs by augmentation and projection.
   Except with probability δ, every energy has relative error at most ε.
   Output contains at most min(m, 768 n L/ε²) records for the [logarithmic
   factor L](../../Algorithms/Laplacian/README.md#resistance-queries-and-spectral-sparsification).
   [Clipping](../../Algorithms/Laplacian/Sparsification/Clip.lean) forces exact return
   whenever it changes ε. For 0 < ε ≤ 1 one bound covers all accuracies.
   Time and peak space are nearly linear for polynomial weight spread,
   with an explicit logarithmic spread term. Width and bits omit spread.

## Owners and resumption

All three parallel assignments and cross-reviews finished. The supervisor
integrated selected commits and owns the shared [parameter compiler](../../Computation/Parameters/Cache/Metered.lean),
address safety, resource bounds and final verification. Resume from integration.
Avoid replaying commits from the source branches.
The [dependency audit](../../Audit.lean) allows Laplacian to reuse Numerics for
relative roots and Graph.MaxFlow to specialize Solvers.BoxSimplex.

| Assignment | Worktree under /tmp | Branch under codex/ |
|---|---|---|
| Recovered Chebyshev, flow and JL | lma-chebyshev, lma-flow, lma-jl | chebyshev-iteration, end-to-end-flow, jl-reduction |
| Spectral, halving and setup | lma-r23-spectral | research-spectral |
| Routing, acceleration and space | lma-r23-routing | research-routing-setup |
| Sketches, root preparation and clipping | lma-r23-sketch | research-sketch-cache |
| Supervisor, recursive solve and sampling | lma-r23-cost, lma-r23-meter | research-resource-review, research-sampling-queries |

The recovered work runs through `4142a98`, `4c7c826` and `6a93b24`. The
overlapping quadratic form variant `fdf7f22` was deferred. Full verification
passed through `8b01e5c` (2,819 modules). Integration `75e7d5e` adds the
recursive solve and tighter space and sampling bounds. Its full build
passed 12,979 jobs, the audit covered 64,849 declarations and the fresh
kernel replay passed all 2,838 modules. The guides checked 579 focused imports.
Refresh roots and the import map after edits. Check affected clients and run
`bash scripts/verify.sh` for the full build, audits and kernel replay.

## Prioritized follow-up

1. Hutchinson from finite sign moments, then Hutch++ with a charged projection.
2. Deterministic spectral sparsification using the shared spectral estimates.
3. Polynomial-time SDP solving to remove NonuniformCut's solver assumption.
4. Improve the accuracy-independent flow space bound to nearly linear. Replace
   dense recursive materialization with a sparse chain and account for nested
   workspace. Generic nesting currently has an operator-query estimate.
