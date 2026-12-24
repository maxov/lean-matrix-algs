# General convex optimization and semidefinite programming

Work on `codex/general-sdp` from `3199716`. Read [architecture](docs/ARCHITECTURE.md),
[workflow](CONTRIBUTING.md) and the [topic index](docs/TOPICS.md).
The [previous research results](docs/history/RESEARCH.md) remain on main.
Target uniform polynomial binary time and space, including oracle calls,
preparation, copies and output. Count precision and geometric bounds in bits.

## Owners and first milestones

| Owner | Branch under codex/ | Worktree | First result |
|---|---|---|---|
| Sketch | sdp-ellipsoid | /tmp/lma-sdp-ellipsoid | Rational ellipsoid cuts, contraction and size |
| Spectral | sdp-psd | /tmp/lma-sdp-psd | Rational PSD separation and witness height |
| Routing | sdp-binary | /tmp/lma-sdp-binary | Binary matrix operations and polynomial composition |
| Supervisor | general-sdp | Integration checkout | Pencil interface, certificates, duality and integration |

## Dependencies and targets

1. Verify rational central cuts and a factored update with a grid approximation
   of the transformed normal. Bound all intermediate fractions. Failure rules
   out a retained ball of the stated radius. Derive weak separation and
   optimization reductions in both directions with their geometric hypotheses
   and actual oracle charges. Follow [Grötschel, Lovász and Schrijver](https://www.mpi-inf.mpg.de/fileadmin/inf/d1/ellipsoid-lovasz.pdf).
2. Implement affine symmetric blocks, scalar inequalities and affine equation
   elimination with reconstruction. Negative directions must survive zero
   pivots. Use a bounded saddle problem with a box for variables and a trace
   cap on PSD multipliers. Prove controlled residuals, objective comparison
   and checkable bounded infeasibility alternatives. Prove exact feasibility
   with additive optimization under quantitative relative interior bounds.
   Compare [de Klerk and Vallentin, Theorem 1.1](https://arxiv.org/pdf/1507.03549#page=2).
3. Use the pinned Frontier binary rational encoding and multitape compiler.
   Its polynomial Bareiss solver may handle affine equations. The older
   [unary simulation](Algorithms/Matrix/DotProduct/README.md) alone is
   insufficient. Cover all live sizes and control costs on the actual run.
4. Derive geometric parameters for MaxCut and Lovász theta, then remove the
   [NonuniformCut](Applications/Cut/Nonuniform/README.md) solver and height
   assumptions, including transfers and rounding. Exercise implicit separation
   and a bounded moment relaxation with explicit degree and conditioning.

## Evidence on the integration branch

The first snapshot at `cda595d` passed `bash scripts/verify.sh` with
65,754 declarations audited, 589 focused imports and fresh replay of
2,901 local modules. Later commits still require the same gate.

| Lane | Selected local commits | Evidence |
|---|---|---|
| Ellipsoid | `cab5336`, `c27cb3b`, `0fa1960`, `6bffd1c` | Factored update, determinant, retained ball, oracle and fraction costs |
| Weak reductions | `ac1c405`, `fc06a62`, `26535c4`, `e359a3c` | Both directions in binary, including the precision schedule |
| Separation | `97c4444`, `e725825`, `54dd429`, `772f0ff` | Rational negative witnesses, zero pivots and lists of blocks |
| SDP | `8ff61c7`, `09e8597`, `82a33c7`, `c84ced8`, `71d2161` | Relative interior, exact repair, bounded residuals and binary checking |
| Graph SDPs | `eb5d0e6`, `5e2463e` | MaxCut and theta bounds with derived parameters |
| Moments | `34b2395`, `5a8ac75` | Explicit supports or a fixed level, including support generation |
| NonuniformCut | `bbfe9a6`, `007c555`, `c531197`, `feff2aa` | Point, height, factorization, sufficient coins and binary scores |

## Integration

A failed ellipsoid search excludes a retained ball. Only a separate
certificate proves infeasibility in the box. The bounded affine guarantee
keeps the equations exact and controls both block shifts and box overflow.
It makes no claim about distance to the feasible set. Binary polynomial
bounds cover encoded inputs and do not estimate practical running time.

Sketch on `codex/sdp-factor` is proving the free-cut search, then an
implicit client. Spectral on `codex/sdp-affine` is pricing threshold
selection. Routing on `codex/sdp-round` is composing trials with that
selection. Routing independently reviewed the game, graph clients,
Gaussian comparison, point and factorization. The supervisor is combining
the binary preparation and replay machines with Frontier's native fair-bit
sampler, including both transfers, then checking the output distribution.
Cross-review remaining clients, refresh roots and import maps and rerun
`bash scripts/verify.sh` on the integrated commit. Keep all commits local.

## Backlog after the general solver

1. Hutchinson, then Hutch++ with a charged projection.
2. Deterministic spectral sparsification and sparse recursive preconditioning.
3. Near-linear maximum-flow space independent of accuracy.
4. Faster SDP algorithms and further moment hierarchies.
