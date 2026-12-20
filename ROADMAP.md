# From graph optimization tests to uniform sparsest cut

This test sequence follows the 24-page draft *Uniform sparsest cut by pricing random walks*. Page numbers refer to the draft. The tables give acceptance criteria.

The [uniform cut library](UniformCut/README.md) now proves the approximation guarantee on [indexed graphs](UniformCut/Reference.lean). See [the regression checks](UniformCut/Checks.lean) for cut scoring, [the RAM sweep](UniformCut/SweepRAM.lean) for halving the incumbent and [the exact solver](UniformCut/DenseSolve.lean) for a cubic baseline. The [measured controller](UniformCut/Complete.lean) still depends on routing and solver bounds for near-linear work. A complete RAM implementation would also need to compose the kernels and account for sampling.

## Phase 1

Lean verifies the following four tests. Cut evaluation counts Frontier instructions for a reusable block. Smoothing includes halt. The sweep counts Frontier instructions before halt. The electrical response uses the [structured RAM model](DESIGN.md#machine-specification). Here $m$ counts stored edges, including parallel edges and loops. The [edge-list layout](GraphAlgorithms/README.md) permits zero weights and disconnected graphs.

| Test | What Lean proves | RAM step budget |
| --- | --- | --- |
| 1. [Weighted cut evaluator](GraphAlgorithms/CutCall.lean) (pp. 1–2) | [Cut energy equals boundary capacity](GraphAlgorithms/Cut.lean). Given a nonempty proper side $S$ as a membership vector, `Cut.evaluate_keep` returns $u(\delta S)$, $b(S)=\min(\lvert S\rvert,n-\lvert S\rvert)$ and their ratio. It preserves the graph and the membership vector. | $30+6n+17m$ |
| 2. [Graph smoothing](GraphAlgorithms/Smoothing.lean) (p. 6) | `Smoothing.unique_minimizer` and `minimizer_iff` characterize the optimum of $\lVert y-x\rVert_2^2+y^\top L_wy$ by $(I+L_w)f=x$. Starting at zero, [`program_error`](GraphAlgorithms/SmoothingWork.lean) proves $\lVert y_k-f\rVert_2\le (1-1/B)^k\lVert f\rVert_2$. | $49+15n+22m+k(30+19n+38m)$ |
| 3. [Two-sided median sweep](GraphAlgorithms/SweepScan.lean) (pp. 10–12) | For nonconstant scores, `Sweep.program_spec` returns a minimum-expansion cut among nonempty [strict squared thresholds](GraphAlgorithms/SweepMedian.lean) on both sides of a median. It never splits ties. | $60+107n+19n\lfloor\log_2 n\rfloor+41m$ including the sort |
| 4. [Electrical currents and the stopped walk](GraphAlgorithms/Banked/Electrical.lean) (pp. 2–6) | `Electrical.dense_spec` computes voltages, currents and escape mass from a cut indicator. The [exact solver](GraphAlgorithms/Banked/ElectricalDense.lean) assembles and inverts $I+L_w$ once. | $57+43n+69n^2+75n^3+110m$ for setup and the first query |

The [smoothing program](GraphAlgorithms/SmoothingInit.lean) computes $B=1+2\max_i d_i^w$ and performs $y\gets y-(y+L_wy-x)/B$. The convergence proof also works with any larger $B$. For a cut indicator, `Smoothing.cut_minimum` identifies the minimum objective with the total escape mass. The number of iterations needed for a given accuracy depends on $B$.

The [tournament sort](MatrixAlgorithms/Sort.lean) builds both rank arrays. [`Tournament.repair_spec`](MatrixAlgorithms/TournamentSort.lean) charges each repair for the path to the root. Given ranks, the [scan](GraphAlgorithms/SweepScan.lean) adds each edge to an interval of prefix boundaries, admits only strict gaps, then reconstructs the winner once. It uses at most $52+48n+41m$ steps. [`Sweep.scored_spec`](GraphAlgorithms/SweepScore.lean) also returns the winner's numerical score, charging $37+13n+17m$ for the copy, setup and cut evaluator.

### Electrical guarantees and assumptions

- The [resolvent](GraphAlgorithms/ElectricalBase.lean) $P=(I+L_w)^{-1}$ is symmetric, nonnegative and row-stochastic. The [first-event recurrence](GraphAlgorithms/ElectricalWalk.lean) has limiting endpoint law $P$. The proof starts from discrete stop and jump probabilities. Constructing continuous-time clocks and implementing random sampling remain separate tasks.
- [`Electrical.escape` and `fast_outflow`](GraphAlgorithms/ElectricalCut.lean) prove cancellation, identity (1), and the $b(S)/8$ bound when $x^\top P x\le 3\lVert x\rVert_2^2/4$ for every centered $x$. [`load_formula`](GraphAlgorithms/ElectricalLoad.lean) proves (2) as an attained maximum over colorings. The positive normalizing capacity is a separate argument from the jump rate.
- With an [exact shifted solver](GraphAlgorithms/Banked/ElectricalRAM.lean), each query costs the solver call plus at most $14m+15n+9$ steps. The dense implementation takes at most $18+20n+21n^2+14m$ per query after setup. [`Measured.escape_limit`](GraphAlgorithms/Banked/ElectricalComplexity.lean) connects the RAM output to the limiting escape mass. The nearly linear sparse solver remains an assumption for the fast algorithm.

### Exact regression cases

The tests use the unit path $1–2–3–4$ with zero-based indices in Lean.

| Check | Verified result |
| --- | --- |
| [Cut](GraphAlgorithms/CutChecks.lean) and [sweep](GraphAlgorithms/SweepChecks.lean) | The first two vertices give capacity $1$, balance $2$ and expansion $1/2$ within 105 steps. A single endpoint has expansion $1$. The signal $(5,3,-3,-5)$ has energy $44$, squared norm $68$ and best expansion $1/2$. Sorting and sweeping cost at most 764 instructions through halt, or 904 including the copy and scoring. |
| [Electrical response](GraphAlgorithms/Banked/ElectricalPath.lean) (p. 4) | With the first two vertices as starts, the voltage is $(6,5,2,1)/7$, the left-to-right current is $(1,3,1)/7$ and the outflow is $3/7$ within 6,463 steps. |
| [Loads at vertex 2](GraphAlgorithms/PathLoads.lean) (p. 19) | At unit normalized capacities the two incident edges have maximum loads $8/21$ and $9/21$. Their mean square is $145/882$. |
| [Overlapping spectral conditions](GraphAlgorithms/Overlap.lean) (p. 15) | A single edge of rate $1/3$ has centered walk eigenvalue $3/5$. It satisfies the fast condition and admits a qualifying sweep. |

[Smoothing checks](GraphAlgorithms/SmoothingChecks.lean) prove a one-step optimum on a unit edge and safe execution on empty input. [`SweepChecks`](GraphAlgorithms/SweepChecks.lean) checks tied scores. [Cut checks](GraphAlgorithms/CutChecks.lean) cover invalid sides, parallel edges, reversed orientations, zero capacity and a self-loop. To rerun just the Phase 1 checks in the Nix shell, use `lake build GraphAlgorithms.CutChecks GraphAlgorithms.SmoothingChecks GraphAlgorithms.SweepChecks GraphAlgorithms.Banked.Electrical`. The full project audit is `lake env lean Audit.lean` after `lake build`.

## Further proof milestones

The [sparse solver](SPARSE_SOLVER.md) implements the relative energy guarantee needed in milestone 11. Phase A gives an [exact RAM builder](UniformCut/ExactElimination.lean) with dense updates. Phase B gives a [sparse builder](GraphAlgorithms/Banked/IncidenceBuilder.lean) with a [measured expected setup bound](GraphAlgorithms/Banked/IncidenceMeasured.lean) under the finite sampling law. Phase C gives [simultaneous spectral concentration](GraphAlgorithms/Banked/LogarithmicSplit.lean) with a square-logarithmic split count and [exponential work tails](GraphAlgorithms/Banked/DrawTail.lean). The [checked program](UniformCut/NearLinearWork.lean) has nearly linear expected and high-probability step bounds at logarithmic precision using supplied exact-real tickets. [Rate and walk trials](UniformCut/PaperSolve.lean) cover individual systems. Enforcing a step cap and integrating these trials into the adaptive trace remain open.

The following rows retain the original acceptance criteria. See the [uniform cut results](UniformCut/README.md) for current coverage and hypotheses.

| Order | Target | Acceptance criterion |
| --- | --- | --- |
| 5 | **Congestion tests on trees** (pp. 17–18) | Prove (7) with $K=1$ using the cuts formed by deleting tree edges. Use subtree sums to evaluate all test imbalances. Then abstract to a general test family and prove $H_0\le 2K\,\mathrm{OPT}$. |
| 6 | **Multiplicative weights** (pp. 18–19) | Prove the price floor and capped-score bound (9). The update uses the full score. A cut improvement halves the incumbent and preserves all weights. Charge for distributing prices and gathering scores using the actual test representation. |
| 7 | **Conditional approximation theorem** (pp. 20–21) | Assume the congestion-test guarantee and a sequence of valid walk responses. Split ordinary and exceptional currents, average divergence before taking the maximum over tests, and derive the draft's approximation factor with $K$ absent from that factor. |
| 8 | **Two-weight sweep analysis** (pp. 10–12) | Use finite threshold sums to prove the sweep guarantee with energy measured by $w$ and boundary by $c=u/s$. Prove the ground-state identity edge by edge. |
| 9 | **Entropy and rate iteration** (pp. 7–9, 13) | Prove the local entropy inequality (3) and its weighted sum (4). For (6), prove positivity, monotonicity and $M_r^2\le M_{r-1}$. Deduce (5) and the priced second-moment bound. |
| 10 | **Resolvent power method** (p. 14) | First prove deterministic norm halving on a failed step and the contradiction given enough initial projection. Then bound the probability of that projection for a fresh centered Gaussian. Combine with 8–9 for the priced-walk lemma. |
| 11 | **Cauchy sketches and inexact solves** (pp. 22–23) | Prove the median estimate simultaneously over edges, then prove the conservative score bounds. Keep the exact-score constant $6$ separate from the estimated-score constant $258$. Verify residuals, recentering and failure probabilities over adaptive calls. |
| 12 | **Preprocessing and full algorithm** (pp. 22–24) | Verify disconnected inputs, maximum-spanning-tree fallback, clipping and final comparison on original capacities. Compose preprocessing, at most $T+\lfloor\log_2(2K)\rfloor$ calls on successful runs, and all solve, sampling, sorting and output costs. |

**Prioritize milestone 7 early.** Its finite inequalities can be checked independently of the construction of a walk. Keep the target coloring $S$ distinct from the test cut $U$. On p. 20 the bound $\phi(U)\ge H_0$ is available for members of the test family. It cannot be assumed for every cut. In particular, test the proof with different worst test cuts in different rounds.

## What counts as verification

- **Mathematics.** State every hypothesis, including positivity and the distinction between the original and normalized capacities. Separate deterministic implications from probability estimates.
- **Program and cost.** For algorithms, require one finite program for all input sizes, explicit layouts, a postcondition, a concrete cost bound and a growth theorem. Include initialization, copies, conversions and output recovery. Check the build and axiom audit.
- **Model extensions.** The current machine has no sampling, square-root or logarithm instruction. Start with deterministic statements about supplied probes and parameters. Later give a costed sampling model and either implement or explicitly extend the necessary scalar operations. Logarithms used only in proofs incur no runtime cost.
- **External dependencies.** Treat the sparse congestion approximator and the diagonally dominant solver as explicit hypotheses until verified. The solver must cover both $I+L_w$ and $L_a+\operatorname{diag}(1/h)$ with the error guarantees used by each caller. The existing Laplacian contraction contract alone does not give these guarantees. Never charge a single sparse solve for materializing a dense inverse.

The final target is the draft's proposed high-probability $O(\sqrt{\log n})$ approximation in $\widetilde O(m)$ work. Record separately which parts depend on external algorithms, additional machine primitives or numerical assumptions.
