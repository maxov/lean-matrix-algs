# Verified algorithm research

Integration branch `codex/verified-research-dec23` starts at `f5ddb11`.
Keep work local. Read [architecture](docs/ARCHITECTURE.md) and
[contributing](CONTRIBUTING.md) before resuming. The supervisor coordinates
interfaces, paper checks, review, integration and builds.

## Parallel milestones

1. **Accelerated solves.** Continue `codex/chebyshev-iteration` in
   `/tmp/lma-chebyshev` for the two-term recurrence, spectral interval
   and energy bound. Spectral agent on `codex/research-spectral` in
   `/tmp/lma-r23-spectral` implements the loop over stored operators.
   Match the first correction and subsequent weights, including m = M,
   k = 0 and singular systems. Derive a √κ log(1/ε) schedule and charge
   both queries, vector work and initialization. Then investigate
   conjugate gradient and [recursive preconditioning](https://arxiv.org/abs/1003.2958).
2. **Maximum flow.** Continue `codex/end-to-end-flow` in `/tmp/lma-flow`
   to transfer hierarchy owners into the fair solver. Routing agent on
   `codex/research-routing` in `/tmp/lma-r23-routing` sharpens the final
   solve using logarithmically many stages. Compose the online construction,
   terminal solve and restoration to original edges, including normalization
   and all copies. The external solver in [LRW §6](https://arxiv.org/abs/2407.04976)
   and a fair solve on prepared pages each fall short of this goal.
   Next investigate [accelerated box-simplex games](https://arxiv.org/abs/2303.15627).
3. **Random projections and sparsification.** Continue `codex/jl-reduction`
   in `/tmp/lma-jl` for simultaneous sign sketches. Sketch agent on
   `codex/research-sketch` in `/tmp/lma-r23-sketch` connects them to
   Laplacian solves and controls numerical error in all resistance estimates.
   Supervisor owns joint failure budgets and sampling. Implement sign draws,
   solve reuse and leverage sampling with reweighting. Prove spectral accuracy,
   output size and nearly linear work for [Spielman–Srivastava](https://arxiv.org/abs/0803.0929).

## Progress and verification

The baseline builds. Candidate `ed110d6` proves a failure bound
2 exp(−kε²/8) per fixed vector and a finite union bound for one shared
projection. This is a mathematical result. The RAM and accuracy schedules
remain open. Review changes to the original worktrees before incorporating
them. Use `git worktree list` and check dirty files as well as commits.

Run focused Lean builds and regression clients in each checkout. Regenerate
roots with `python3 scripts/roots.py`. Require independent review and
`bash scripts/verify.sh` (full build, audits, clients and fresh kernel
replay) before accepting integrated results. Record the last verified
revision here. Each final guarantee needs one uniform program, its input
domain, correctness through halt, preparation, allocation, copies, output,
instruction and word bounds, peak space, randomness and failure probability.

## Prioritized follow-up

1. Hutchinson using finite sign moments, then Hutch++ with a paid projection.
2. Deterministic spectral sparsification using the shared spectral estimates.
3. Polynomial-time SDP solving to discharge NonuniformCut's solver premise.
