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
2,901 local modules. The expanded build at `bd3aa1e` passed the audit of
67,315 declarations. After the guide check at `d2bb979` exposed a missing
SDP namespace, the corrected focused imports passed independently.

| Lane | Selected local commits | Evidence |
|---|---|---|
| Ellipsoid | `cab5336`, `c27cb3b`, `0fa1960`, `6bffd1c` | Factored update, determinant, retained ball, oracle and fraction costs |
| Weak reductions | `ac1c405`, `fc06a62`, `26535c4`, `e359a3c` | Both directions in binary, including the precision schedule |
| Separation | `97c4444`, `e725825`, `54dd429`, `772f0ff` | Rational negative witnesses, zero pivots and lists of blocks |
| SDP | `8ff61c7`, `09e8597`, `82a33c7`, `c84ced8`, `71d2161` | Relative interior, exact repair, bounded residuals and binary checking |
| Graph SDPs | `eb5d0e6`, `5e2463e` | MaxCut and theta bounds with derived parameters |
| Moments | `34b2395`, `5a8ac75` | Explicit supports or a fixed level, including support generation |
| NonuniformCut | `bbfe9a6`, `007c555`, `c531197`, `feff2aa` | Point, height, factorization, sufficient coins and binary scores |
| Implicit oracle | `f3da557`, `59d4aaa` | Exact sign separation with derived radii, binary optimization |
| Sampling | `42e3ea6`, `498c414`, `64b68de`, `67aef1f` | One machine including both handoffs, physical coin costs, output and failure |
| RAM client | `bc2622d` | Separate calls with computed point, height, widths and clocks |
| Query bound | `8ab9982`, `dc2092e` | 256d²(b+1) queries, focused replay of 168 modules |
| Binary cells | `64d2a65`, `a1e6748` | Unary prefix decoding, reduced arithmetic and successful instruction agreement |
| Lean evaluation | `6a9a7c8` | Materialized factors, 256-update regression and registered example |

## Integration

A failed ellipsoid search excludes a retained ball. Only a separate
certificate proves infeasibility in the box. The bounded affine guarantee
keeps the equations exact and controls both block shifts and box overflow.
It makes no claim about distance to the feasible set. Binary polynomial
bounds cover encoded inputs and do not estimate practical running time.

Sketch (`codex/sdp-implicit`) completed the implicit application and
reviewed moments, PSD, relative optimization and sampling. Spectral
(`codex/sdp-radius`) reviewed the weak reductions and trial scoring, then
sharpened the determinant proof. Routing (`codex/sdp-cut-ram`) completed
the RAM specialization and reviewed the game, affine certificates,
graph relaxations, point, clock, sampler and implicit oracle. The
supervisor integrated these with the native randomized solver.
The separate RAM specialization does not provide cross-model transfers.

A one-variable correlation test timed out at 150 seconds in direct Lean
evaluation. Storing each iterate with a proved compiler equality yielded
a checked result in about 11 seconds. The binary execution bounds use
their own multitape semantics. Spectral reviewed the substitution and
binary cell proofs from Routing (`codex/bit-cell`) and the supervisor.

The build at `a1e6748` passed all targets and the audit of 67,397
declarations. Acceptance requires a clean `bash scripts/verify.sh` on the integrated
commit, including regenerated imports, public clients and fresh kernel
replay. Retain all work locally until new authorization.

## Backlog after the general solver

1. Hutchinson, then Hutch++ with a charged projection.
2. Deterministic spectral sparsification and sparse recursive preconditioning.
3. Near-linear maximum-flow space independent of accuracy.
4. Faster SDP algorithms and further moment hierarchies.
