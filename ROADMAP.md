# Verified algorithm research

Work locally on `codex/verified-research-dec23` from `f5ddb11`. Read the
[architecture](docs/ARCHITECTURE.md), [workflow](CONTRIBUTING.md) and
relevant library guides before resuming. The supervisor owns interfaces,
mathematical review, resource bounds, sampling proofs and full integration.
Keep the lanes in separate local worktrees.

## Priorities and owners

1. **Accelerated solves** in `/tmp/lma-r23-spectral`,
   `codex/research-spectral`. [Chebyshev](Algorithms/Solvers/README.md#preconditioned-chebyshev-iteration)
   has a singular energy theorem, executable rational arrays and a uniform
   exact-real RAM with logarithmic width, peak and time through halt.
   At most ⌈√κ log(2/ε)/2⌉₊ steps suffice. The guide documents a zero
   denominator in [Koutis–Miller–Peng §9](https://arxiv.org/pdf/1003.2958v3#page=15).
   Conjugate gradient proves Krylov optimality and termination by rank.
   Its sparse RAM solves consistent symmetric PSD systems in n passes.
   [Recursive halving](Algorithms/Laplacian/Schur/Theory/Preparation.lean)
   constructs a rational chain with a sharp factor-two comparison, cubic
   preparation and at most 6n² reads and edits per iteration. The [RAM
   forward pass](Algorithms/Laplacian/Schur/Machine/Stack.lean) costs at
   most 96n³+2 instructions. Spectral owns reverse materialization and
   the final graph-to-solution program.
2. **Approximate maximum flow** in `/tmp/lma-r23-routing`,
   `codex/research-routing-setup`. The [fixed program](docs/CONGESTION.md#approximate-maximum-flow)
   takes the graph, two terminals and a tolerance. It builds the hierarchy
   and outputs a full flow with a separating cut, including optimum zero.
   The first solver costs near-linear work at fixed accuracy and polynomial
   capacity spread, with quadratic dependence on inverse accuracy up to logs.
   [Box-simplex search](Algorithms/Graph/MaxFlow/Search.lean) shares one
   hierarchy across adaptive queries and repairs the last feasible flow.
   The [game proof](Algorithms/Solvers/BoxSimplex/Theory/Oracle.lean)
   documents the discrepancy in [Algorithms 3 and 4](https://arxiv.org/pdf/2303.15627v2#page=15).
   The [accelerated RAM](Algorithms/Graph/MaxFlow/Accelerated/Complexity.lean)
   now includes the full input and output and charges the setup once. Its
   solve bound is linear in inverse accuracy up to two logarithmic factors.
   The separating cut certifies the aggregate gap. Routing owns peak space.
3. **Random projections and sparsification** in `/tmp/lma-r23-sketch`,
   `codex/research-sketch-cache`. [JL](Algorithms/Matrix/README.md#random-sign-projections)
   computes k from ε and δ. All distances hold jointly, with at most nk
   fair bits and nk+mk+15 changed cells. The [resistance table](Algorithms/Laplacian/Resistance/Automatic.lean)
   reuses one sampled factor on connected support. Queries read the stored
   rows with zero writes. [Spielman–Srivastava](https://arxiv.org/abs/0803.0929)
   gives the sampling target. [General.automatic](Algorithms/Laplacian/Sparsification/Automatic.lean)
   accepts all graphs, ε and δ. An anchor and provenance-preserving projection
   handle disconnected support. Simultaneous energy error is at most ε except
   with probability δ. Output size is bounded by m and 768 n L / ε². Returning
   the input costs zero random bits. Both programs pay parameter costs once.
   Time includes logarithmic weight spread for root approximation. Word width
   is independent of spread. Sketch owns tighter peak space bounds. The supervisor owns the [shared sampling compiler](Computation/Parameters/Cache/Metered.lean).

## Integration and resumption

- Reused `/tmp/lma-{chebyshev,flow,jl}` on `codex/chebyshev-iteration`
  through `4142a98`, `codex/end-to-end-flow` through `4c7c826` and
  `codex/jl-reduction` through `6a93b24`. The independent quadratic
  form variant `fdf7f22` overlaps with resistance estimates and is deferred.
- Full build, audits and kernel replay passed for `c974697` (2,647 modules),
  `60426b7` (2,669), `6ea1d2a` (2,698), `b00b881` (2,736),
  `1bf30d9` (2,764), `f608d24` (2,782) and `7a452fe` (2,791). The last
  milestone fixes repeated matrix construction in Schur preparation.
- Stage 9 through `e502fe9` includes the three-stage sampling budget,
  forward Schur stack and both graph-only flow solvers. Full build and
  audits passed after moving record compilation into Parameters. Check
  kernel replay before acceptance. The next stage should include the
  accuracy-independent sampling caps `0c249b9` from `/tmp/lma-r23-meter`,
  `codex/research-sampling-queries`, and subsequent solver commits.
  Skip duplicate cherry-picks. Refresh roots, test and topic imports,
  and the import map. Run `bash scripts/verify.sh` on integration.
- Require one program with correctness through halt, preparation, allocation,
  copying, output, instruction count, width, peak space, randomness and joint
  failure probability. Report supplied inputs and conditional reductions.

## Prioritized follow-up

1. Hutchinson from finite sign moments, then Hutch++ with a paid projection.
2. Deterministic spectral sparsification using the shared spectral estimates.
3. Polynomial-time SDP solving to remove NonuniformCut's solver assumption.
