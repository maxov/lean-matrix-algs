# Verified algorithm research

Work locally on `codex/verified-research-dec23` from `f5ddb11`. Read
[architecture](docs/ARCHITECTURE.md) and [contributing](CONTRIBUTING.md)
before resuming. The supervisor owns interfaces, review, sampling proofs,
bounds, integration and the complete build. Keep each lane in its worktree.

## Parallel priorities

1. **Accelerated solves.** Spectral agent in `/tmp/lma-r23-spectral`,
   `codex/research-spectral`. [Chebyshev](Algorithms/Solvers/README.md#preconditioned-chebyshev-iteration)
   now has a singular energy theorem, executable rational arrays and
   a tolerance-driven uniform exact-real program with time, logarithmic
   width and peak changed-cell bounds. The stopping proof uses at most
   ⌈√κ log(2/ε)/2⌉₊ iterations. The guide records the zero denominator in
   [Koutis–Miller–Peng §9](https://arxiv.org/pdf/1003.2958v3#page=15).
   The sparse specialization has a logarithmic word bound. Next integrate
   the nested preconditioner theorem and investigate conjugate gradient.
2. **Approximate maximum flow.** Routing agent in `/tmp/lma-r23-routing`,
   `codex/research-routing-setup`. [Online solver](docs/CONGESTION.md#approximate-maximum-flow)
   constructs the congestion approximator and returns a cut and original
   feasible flow. The charged solve is quadratic in inverse accuracy up to
   logarithms. The family specializes to n,m,positive-edge count and scale.
   It builds its request from the two terminals and one real tolerance.
   Next integrate runtime parameter measurement and fixed compilation.
   [Box-simplex bisection](Algorithms/Graph/MaxFlow/Theory/Bisection.lean)
   assumes a saddle oracle. Branch to zero for q = cut = 0 in the executable
   reduction. Discharge the adaptive oracle using [accelerated games](https://arxiv.org/abs/2303.15627).
3. **Random projections and sparsification.** Sketch agent in
   `/tmp/lma-r23-sketch`, `codex/research-sketch-chebyshev`. [JL](Algorithms/Matrix/README.md#random-sign-projections)
   has a finite sign law and a supplied-matrix kernel. The [resistance
   table](Algorithms/Laplacian/README.md#resistance-queries-and-spectral-sparsification)
   normalizes once and reuses one sampled factor. For connected support,
   all pairs fail with probability ≤ 2/K. For n > 1, ε ≤ 1/2 the
   [Spielman–Srivastava](https://arxiv.org/abs/0803.0929) finite law gives
   failure ≤ 3/K with ideal edge draws, ≤ 4/K with bounded-bit draws.
   The discrete factor and bounded draw and scan budgets give 5/K for
   resistance and 7/K for sparsification with all randomness in fair bits.
   Normalization, dyadic roots and paid signed demands have RAM proofs.
   Assemble the sampler, solver loop, score scan, cumulative search and
   output with near-linear work. Include disconnected and trivial cases.

## Integration and resumption

- Reused `/tmp/lma-{chebyshev,flow,jl}` on `codex/chebyshev-iteration`
  through `4142a98`, `codex/end-to-end-flow` through `4c7c826` and
  `codex/jl-reduction` through `6a93b24`. The independent quadratic
  form variant `fdf7f22` overlaps with resistance estimates and is deferred.
- Active lanes integrated through `986bbdb`, `46475a1` and `93afa0a`,
  respectively. Skip duplicate `0f6057f`. Next review `223ae40`, `50a8f04`
  and `7da92b5`. Inspect `git worktree list`, local changes and new commits.
- The integrated candidate passes the full build, dependency and Frontier
  audits. Guide tests and kernel replay are in progress. Only accept after
  independent review and `bash scripts/verify.sh` including complete replay.
  Regenerate roots with `python3 scripts/roots.py` and update the import map.
- Require one program with correctness through halt, preparation, allocation,
  copying, output, instruction count, width, peak space, randomness and joint
  failure probability. Report supplied inputs and conditional reductions.

## Prioritized follow-up

1. Hutchinson from finite sign moments, then Hutch++ with a paid projection.
2. Deterministic spectral sparsification using the shared spectral estimates.
3. Polynomial-time SDP solving to remove NonuniformCut's solver assumption.
