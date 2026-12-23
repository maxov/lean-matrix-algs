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
   dimension-reducing Schur recursion. Nested Chebyshev already composes
   singular spectral bounds and query counts. Conjugate gradient proves
   Krylov optimality, termination by rank and a guarded 24-register program.
   The sparse specialization solves consistent symmetric PSD systems in
   n passes without a supplied spectrum.
2. **Approximate maximum flow.** Routing agent in `/tmp/lma-r23-routing`,
   `codex/research-routing-setup`. [Online solver](docs/CONGESTION.md#approximate-maximum-flow)
   constructs the congestion approximator and returns a cut and original
   feasible flow. The charged solve is quadratic in inverse accuracy up to
   logarithms. A fixed program measures the graph and builds its request
   from the two terminals and one tolerance. Work is near-linear in input
   size for fixed accuracy and polynomial positive capacity spread.
   [Bisection](Algorithms/Graph/MaxFlow/Theory/Bisection.lean) still assumes
   a saddle oracle. [Box-simplex](Algorithms/Solvers/BoxSimplex/Theory/Convergence.lean)
   gives gap (1+64 log d)/N + 160δ and documents the discrepancy between
   [Algorithms 3 and 4](https://arxiv.org/pdf/2303.15627v2#page=15).
   Next supply field exponentials and pay for the adaptive reduction.
   Branch to zero for q = cut = 0.
3. **Random projections and sparsification.** Sketch agent in
   `/tmp/lma-r23-sketch`, `codex/research-sketch-chebyshev`. [JL](Algorithms/Matrix/README.md#random-sign-projections)
   now generates one shared sign table and jointly preserves all distances
   on the projected table. The two-stage RAM charges both halts. Source
   registers and k are supplied. Tighten source prefix space and setup.
   The [resistance
   table](Algorithms/Laplacian/README.md#resistance-queries-and-spectral-sparsification)
   normalizes once and reuses one sampled factor. For connected support,
   all pairs fail with probability ≤ 2/K. For n > 1, ε ≤ 1/2 the
   [Spielman–Srivastava](https://arxiv.org/abs/0803.0929) finite law gives
   failure ≤ 3/K with ideal edge draws, ≤ 4/K with bounded-bit draws.
   The discrete factor and bounded draw and scan budgets give 5/K for
   resistance and 7/K for sparsification with all randomness in fair bits.
   Normalization, roots, signed demands, packed solves and readouts have
   RAM proofs. Sketch owns the factor-to-score composition. Supervisor owns
   the [ticket sampler](Algorithms/Laplacian/Sampling/Quantile/Random.lean),
   graph emission, randomness and full cost assembly. Next pass normalized
   COO and scale at 0, scores via register 20, k, radix and tape via 21–23.
   Include disconnected and trivial cases.

## Integration and resumption

- Reused `/tmp/lma-{chebyshev,flow,jl}` on `codex/chebyshev-iteration`
  through `4142a98`, `codex/end-to-end-flow` through `4c7c826` and
  `codex/jl-reduction` through `6a93b24`. The independent quadratic
  form variant `fdf7f22` overlaps with resistance estimates and is deferred.
- Active lanes integrated through `ebb2aed`, `5507d8b` and `660db3c`.
  Skip duplicates `0f6057f`, `1ca6894` and `f1c1538`. Inspect worktree
  status and new commits before continuing.
- Complete `bash scripts/verify.sh` passed for `c974697` (2,647 modules)
  and `60426b7` (2,669 modules, 59,469 declarations). Independent reviews
  covered fixed flow, JL and resistance laws. Current integration build
  and replay in progress. Regenerate roots via `python3 scripts/roots.py`,
  manual test imports and the import map before rerunning the full gate.
- Require one program with correctness through halt, preparation, allocation,
  copying, output, instruction count, width, peak space, randomness and joint
  failure probability. Report supplied inputs and conditional reductions.

## Prioritized follow-up

1. Hutchinson from finite sign moments, then Hutch++ with a paid projection.
2. Deterministic spectral sparsification using the shared spectral estimates.
3. Polynomial-time SDP solving to remove NonuniformCut's solver assumption.
