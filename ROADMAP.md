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

| Lane | Local commits | Checked result | Next step |
|---|---|---|---|
| Ellipsoid | `cab5336`, `c27cb3b`, `0fa1960` | Rounded direction, determinant bound, retained ball, common grid | Weak reductions and exact optimization |
| Binary | `59b5815`, `25b6a66` | `Tests.Bits.Ellipsoid` and rational matrix clients | Price both reductions |
| PSD | `97c4444`, `e725825`, `54dd429` | `Tests.Matrix.Separation` and `SeparationBinary` | Compose block oracles and eliminate affine equations |
| SDP | `db2082b`, `c68fb4b` | Sion saddle, dual certificate and exact rational repair | Compile the joint constraints and bound their interior |

A central cut may return a zero normal only for an empty target. The
geometric theorem needs no global outer bound if the retained ball is
inside the initial ellipsoid. The binary iteration theorem assumes a
uniform implementation of the oracle on lists. Its state bound is
independent of the magnitudes of the normals. The saddle proof constructs
a real solution of the **penalized** game. A rational output requires the
separate interior and execution proofs.

## Integration

The baseline is verified. All four new lanes are in progress. Cross-review
proofs, refresh generated roots and import maps, run focused tests and run
`bash scripts/verify.sh` for the full build, audits and fresh kernel replay
before accepting each integrated milestone. Keep commits local.

## Backlog after the general solver

1. Hutchinson, then Hutch++ with a charged projection.
2. Deterministic spectral sparsification and sparse recursive preconditioning.
3. Near-linear maximum-flow space independent of accuracy.
4. Faster SDP algorithms and further moment hierarchies.
