# Verified algorithm research

Work locally on `codex/verified-research-dec23` from `f5ddb11`. Read
[architecture](docs/ARCHITECTURE.md) and [contributing](CONTRIBUTING.md)
before resuming. The supervisor owns interfaces, review, sampling proofs,
bounds, integration and the complete build. Keep each lane in its worktree.

## Parallel priorities

1. **Accelerated solves.** Spectral agent in `/tmp/lma-r23-spectral`,
   `codex/research-spectral` then `codex/research-jl-fixed`.
   [Chebyshev](Algorithms/Solvers/README.md#preconditioned-chebyshev-iteration)
   now has a singular energy theorem, executable rational arrays and
   a tolerance-driven uniform exact-real program with time, logarithmic
   width and peak changed-cell bounds. The stopping proof uses at most
   ⌈√κ log(2/ε)/2⌉₊ iterations. The guide records the zero denominator in
   [Koutis–Miller–Peng §9](https://arxiv.org/pdf/1003.2958v3#page=15).
   [Schur chains](Algorithms/Laplacian/Schur/Theory/Chain.lean) lift a
   smaller approximate inverse and price all recursive queries and edits.
   Supplied chains still need construction and RAM execution. The
   spectral agent has resumed this work. Conjugate gradient proves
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
   [Accelerated bisection](Algorithms/Graph/MaxFlow/Theory/Simultaneous.lean)
   discharges the saddle oracle for all terminals and tolerances on one
   hierarchy. The [game proof](Algorithms/Solvers/BoxSimplex/Theory/Oracle.lean)
   documents the discrepancy in [Algorithms 3 and 4](https://arxiv.org/pdf/2303.15627v2#page=15).
   A resident RAM query uses sparse signed and absolute operators.
   The [operator builder](Algorithms/Graph/MaxFlow/BuildOperators.lean)
   charges 56 + 688·levels·edges instructions for both signed operators.
   Next pay for adaptive thresholds, recovery and the full driver.
3. **Random projections and sparsification.** Sketch agent in
   `/tmp/lma-r23-sketch`, `codex/research-sketch-resident`. [JL](Algorithms/Matrix/README.md#random-sign-projections)
   computes k from ε and δ and generates a shared sign table in one
   fixed program. All distances hold jointly with at most nk bit queries
   and nk+mk+15 changed cells.
   The [resistance
   table](Algorithms/Laplacian/README.md#resistance-queries-and-spectral-sparsification)
   normalizes once and reuses one sampled factor. For connected support,
   all pairs fail with probability ≤ 2/K. For n > 1, ε ≤ 1/2 the
   [Spielman–Srivastava](https://arxiv.org/abs/0803.0929) finite law gives
   failure ≤ 3/K with ideal edge draws, ≤ 4/K with bounded-bit draws.
   The discrete factor and bounded draw and scan budgets give 5/K for
   resistance and 7/K for sparsification with all randomness in fair bits.
   [Fixed sparsification](Algorithms/Laplacian/Sparsification/Width.lean)
   now executes from graph, K and Y through halt with logarithmic width,
   clock, peak, query and failure bounds. The [work theorem](Algorithms/Laplacian/Sparsification/Work.lean)
   charges quadratic accuracy dependence only on the vertex term.
   [All-pairs RAM](Algorithms/Laplacian/Resistance/NearLinear.lean)
   shares the fixed driver. Queries reuse the table with zero writes.
   Sketch is tightening resource bounds. [Augmentation](Algorithms/Laplacian/Sparsification/Theory/Augmentation.lean)
   joins all components to an anchor. Its RAM setup and projection preserve
   the sampled origin needed to exclude spurious intercomponent edges.
   Supervisor is compiling the complete disconnected program in
   `/tmp/lma-r23-cost` on `codex/research-sparsification-cost` after `00c48e4`.

## Integration and resumption

- Reused `/tmp/lma-{chebyshev,flow,jl}` on `codex/chebyshev-iteration`
  through `4142a98`, `codex/end-to-end-flow` through `4c7c826` and
  `codex/jl-reduction` through `6a93b24`. The independent quadratic
  form variant `fdf7f22` overlaps with resistance estimates and is deferred.
- Active lanes integrated through `0e4ddf9` and `fc751ac` (spectral),
  `44449e5` (routing), `1df706d` (sketch). Skip duplicates `0f6057f`,
  `1ca6894`, `30a4fe0` and `f1c1538`. Inspect worktree status first.
- Complete `bash scripts/verify.sh` passed for `c974697` (2,647 modules),
  `60426b7` (2,669), `6ea1d2a` (2,698) and `b00b881` (2,736). Reviews covered
  fixed flow, JL, resistance laws, sampling and the connected driver.
  Full verification running for the next integration. Regenerate roots via `python3 scripts/roots.py`,
  manual test imports and the import map before the complete gate.
- Require one program with correctness through halt, preparation, allocation,
  copying, output, instruction count, width, peak space, randomness and joint
  failure probability. Report supplied inputs and conditional reductions.

## Prioritized follow-up

1. Hutchinson from finite sign moments, then Hutch++ with a paid projection.
2. Deterministic spectral sparsification using the shared spectral estimates.
3. Polynomial-time SDP solving to remove NonuniformCut's solver assumption.
