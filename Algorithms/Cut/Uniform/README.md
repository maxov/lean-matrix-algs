# Uniform sparsest cut by pricing random walks

The reference controller gives an $O(\sqrt{\log n})$ approximation under the graph assumptions below. Start with [RAM.reference](Reference/Policy.lean) for the repository's edge-list graphs or [Work.reference](Reference/Theory/Results.lean) for arbitrary finite vertex and edge types. The [measured controller](Complexity/Theory/Complete.lean) has a separate near-linear work bound conditional on efficient graph primitives.

```lean
import Algorithms.Cut.Uniform.Reference.Policy
import Algorithms.Cut.Uniform.Score.List
import Algorithms.Cut.Uniform.Complexity.Theory.Complete
open UniformCut

#check RAM.reference
#check RAM.scoreList_work
#check Work.measured
```

| Question | Declaration | What Lean checks |
|---|---|---|
| Do we obtain an approximation without a routing oracle? | [Work.reference](Reference/Theory/Results.lean) | For each input graph and each natural $c$, one causal policy on all tapes has failure probability at most $n^{-c}$. It uses singleton cuts and at most $5n^{39}$ outer calls. |
| How much does that policy cost? | [Work.reference_measured](Reference/Theory/SingleWork.lean) | Under polynomial prices for setup and each solve, a polynomial work bound holds on every tape. |
| How does randomized preparation affect the final guarantee? | [RAM.generated](Reference/Generated.lean) | With b = 12 bits(n), the combined failure bound is 2⁻ᵇ + n⁻ᶜ. The controller uses the generated family on every preparation tape. On successful preparation, the same theorem supplies [construction traces](../../Graph/Congestion/Construction.lean) under the stated prices. |
| Can we use the computed fair solver? | [RAM.scheduled](Reference/Scheduled.lean) | The measured solver fits the setup budget for p ≥ 711. The trace still charges local preparation, and total controller work requires a solve bound. |
| Can we get a polylogarithmic round bound without supplying cuts? | [Work.bottomUp](Reference/Theory/BottomUp.lean) | The [congestion hierarchy](../../../docs/CONGESTION.md) supplies its own family and routing proof. The finite reference search has no near-linear setup bound. |
| What changes with a good partition family? | [Work.fast](Reference/Theory/Results.lean) | A polylogarithmic round bound, the same approximation and failure guarantee, and a work bound for any sequence of frames within the cap. |
| Does the measured replay produce the right cut? | [Work.measured](Complexity/Theory/Complete.lean) | The probability bound is about the vertex list produced by that replay, with the original-graph fallback. It includes small integer codes for every probe used by the schedule. The block count holds even on bad tapes. |
| Can a solver fail or time out? | [Work.capped](Complexity/Theory/Capped.lean) | A transfer theorem for causal implementations using approximate, randomized solves. A valid numerical trace is required only after successful setup, accepted trials and bounded draws. |

## Source map

[Analysis](Analysis/) · [Complexity](Complexity/) · [Cut](Cut/) · [Examples](Examples/) · [Experiment](Experiment/) · [Network](Network/) · [Rounding](Rounding/) · [Routing](Routing/) · [Weights](Weights/)

| Task | Where to look |
|---|---|
| Score or improve a cut | [Cut](../) defines the model. [Score](Score/) evaluates a listed side, [LocalSearch](LocalSearch/) improves it and [Sweep](Sweep/) handles threshold order. |
| Find a guarantee | The [approximation results](Reference/Theory/) specialize to graph inputs in [Reference](Reference/). [Complexity](Complexity/Theory/) records work assumptions, error budgets and the transfer to a fallible solver. |
| Analyze a walk | [Network](Network/Theory/) contains electrical and rate identities. [Spectral estimates](Spectral/Theory/) support the [power trial](Spectral/). [Analysis](Analysis/Theory/) includes the [Cauchy law](Analysis/Theory/Cauchy/). [Rounding](Rounding/Theory/) handles precision. |
| Follow the controller | [Routing](Routing/Theory/) describes routing hypotheses, [Weights](Weights/Theory/) updates prices, [Experiment](Experiment/Theory/) handles observed draws, and [Trials](Trials/) implements the sketch. See [tape laws](Trials/Theory/) for repeated trials. |
| Price a family of cuts | [SparseTests](SparseTests/) implements [edge and boundary tests](SparseTests/Theory/). It includes [ownership tables](SparseTests/Owners/) and [RAM pricing](SparseTests/RAM/). [Game](Game/) links prices to actual calls. |
| Charge a linear solve | [Solver](Solver/) compares dense, exact, sparse and sampled routes. [Examples](Examples/Theory/) gives an explicit factor on a chain. |

[Mathematics](Theory.lean) · [Public root](../Uniform.lean) · [Tests](../../../Tests/Cut/Uniform/) · [Project index](../../../docs/TOPICS.md)

## Stateful improvement on the original graph

Use [`Algorithms.Cut.Uniform.LocalSearch.Theory.Minimum`](LocalSearch/Theory/Minimum.lean) for the mathematics or [`Algorithms.Cut.Uniform.LocalSearch.Work`](LocalSearch/Work.lean) for the [callable implementation](../../../Tests/Cut/Uniform/LocalSearch.lean). See the [topic index](../../../docs/TOPICS.md#sparsest-cut) for the other routes.

[Improve.pass](LocalSearch/Theory/Pass.lean) visits vertices in numerical order. Each trial toggles the current membership bit and [computes uniform sparsity](LocalSearch/Score.lean) from the actual graph, including the size of each side. [The decision](LocalSearch/Step.lean) accepts a strictly better valid cut and undoes every other flip. It rejects an empty or full side before comparing scores. Success updates the current score, so later vertices see the new side. This coordinate-descent algorithm works on the original edge list with a valid initial indicator. It requires no owner table, random bits, solve, plan or candidate stream.

[Improve.call](LocalSearch/PassWork.lean) reestablishes the same input representation and permits changes only to the n indicator cells in memory. `Improve.run` takes at most 17m + 6n + 32 + n(17m + 6n + 44) instructions through halt. The dimension, every endpoint, both side sizes and all score calculations come from the encoded input.

[Search.run](LocalSearch/Work.lean) keeps the previous score and starts the next pass directly in the state left by the previous one. Write P = n(17m + 6n + 44) + 4. With r strictly improving passes it takes at most 17m + 6n + 31 + P + r(P + 2) instructions, including the final unsuccessful pass and halt. The proof uses a [decreasing rank](LocalSearch/Theory/Minimum.lean) bounded by 2ⁿ. Width is logarithmic in m + n + 1. The rank is never computed or stored. [The four-vertex path](../../../Tests/Cut/Uniform/Improve.lean) stops at {0, 1} from {0} within 1,068 instructions.

`Improve.correct` proves that the output is valid, is at least as good as the initial cut and admits no strictly improving valid one-vertex change. Local optimality gives no global approximation ratio here. The random-walk controller below retains its own separate calls and assumptions.

## Verified RAM implementations

For a `GraphAlgorithms.Graph n m`, vertices and edges have types `Fin n` and `Fin m`. [Score/Basic.lean](Score/Theory/Basic.lean) identifies a duplicate-free vertex list with its finite set and proves that validity, capacity, balance and expansion agree. `RAM.evaluate_work` computes all three in O(m + n + 1) instructions on Frontier given an edge list and a membership vector. The [reusable call](Score/Evaluate.lean) preserves both the graph and the membership vector. It accepts a destination after the input and takes at most 17m + 6n + 30 instructions. [RAM.reference](Reference/Policy.lean) counts timeout as failure. On success the returned finite set meets both approximation bounds against **every** valid competitor on the original capacities.

| Proof | What the program or identity provides |
|---|---|
| [RAM.scoreList_spec](Score/List.lean) | Copy the k vertex indices to scratch, clear the vector, mark the listed vertices and score the result. The bound through halt is $54+10n+17k+17m$ instructions. |
| [RAM.sweep_halves](Sweep/Work.lean) | For a valid walk and a nonzero centered iterate meeting the energy bound, sort the vertices, build ranks and return a cut of expansion at most half the incumbent in $O(m+n\log n)$. [RAM.scan_halves](Sweep/Work.lean) handles supplied ranks and a threshold witness. |
| [Valid.load_formula](Network/Theory/Electrical.lean) | Identify the stopped-walk kernel with the matrix inverse in `GraphAlgorithms.Electrical`. For each edge, some cut attains its normalized current bound. |
| [RAM.solve_spec](Solver/Dense.lean) | Assemble $L+\operatorname{diag}(d)$ from the graph and the positive diagonal, then solve exactly in $48n^3+41n^2+38n+62m+74$ instructions under `SDD.Bounds`. |
| [RAM.dominant_solve](Solver/Sparse.lean) | Under $d_i\ge\deg_w(i)$, compute a diagonal preconditioner and reach relative energy accuracy $2^{-p}$ in $O((p+1)(n+m+1))$ steps. |
| [RAM.sparse_query](Solver/Sparse.lean) | With a good supplied factor of $q$ elimination operations, reach the same accuracy in $O((p+1)(n+m+q+1))$ steps. [The sparse solver guide](../../../docs/history/SPARSE_SOLVER.md) describes the assumptions and tests. |
| [RAM.Exact.sdd_solve](Solver/Exact.lean) | From any positive shifts and edge list, build the factor and solve exactly in $O(1+m+n^3)$ steps. A subsequent query takes $34q+20n+37$ steps at most. |
| [RAM.Exact.lap_solve](Solver/Exact.lean) | With zero shifts and consistent demand, solve the original Laplacian at the same cost, including disconnected graphs. |
| [RAM.sampled_solve](Solver/Sampled.lean) | Build the projected factor from the graph, shifts and exact-real tickets, then query it. The [builder](../../Laplacian/Factor/Storage/Builder.lean) charges the actual elimination path. Accuracy requires small total perturbation. [A singleton check](../../../Tests/Cut/Uniform/Sampled.lean) proves accuracy for every tape. |
| [RAM.sampled_trial](Solver/SampledTrial.lean) | For $k>0$, use $8k(n+1)(1+\mathrm{clog}_2 n)$ copies per edge. With probability at least $1-2/k$, build and solve within the stated step budget for every right-hand side. |
| [RAM.checked_trial](Solver/CheckedTrial.lean) | On loop-free inputs with sufficient precision, recompute the residual, set an accept bit and retain the same probability guarantee. [The path test](../../../Tests/Cut/Uniform/Trial.lean) uses the sharper harmonic sum. |
| [RAM.checked_within](Solver/CheckedAlgorithm.lean) | Frontier uniform search takes a sampled problem and threshold and returns a vector and an accept bit. [RAM.expected_checked](Solver/CheckedTrial.lean) bounds the average number of executed steps, including rejections. |
| [RAM.near_trial](Solver/NearLinearTrial.lean) | With $1024(1+\mathrm{clog}_2 n+\mathrm{clog}_2 k)^2$ copies per edge, the solve meets its accuracy and step bounds for all right-hand sides and precisions with probability at least $1-2/k$. |
| [RAM.expected_near and RAM.near_bigO](Solver/NearLinearWork.lean) | Setup, query and verification cost $O((m+n+1)h^3(h+p))$ in expectation and with the same probability, where $h=1+\mathrm{clog}_2(m+n)+\mathrm{clog}_2 k$. |
| [RAM.rate_trial and RAM.walk_trial](Solver/PaperSolve.lean) | Instantiate the checked program at the cut algorithm's bit schedule, with the rate or walk bounds and the corresponding RHS norm limit. |
| [SparseTests.scatterRAM_time](SparseTests/Scatter.lean) | Given stored keys and increments, initialize $k$ destinations and accumulate $u$ updates in exactly $18+4k+11u$ instructions through halt. Repeated keys and zero increments are charged. `accumulation_time` sums the separate passes using the controller’s write count. Generating the streams is separate. |

[List input](Score/Listed.lean) consists of the edge count, interleaved source, target and weight triples, vertex count and a length-prefixed list of vertex numbers. There is no membership vector on entry. The [marking pass](Score/Mark.lean) replaces the list with its indicator. Distinctness ensures each marked entry equals one. Since k < n, the copy fits beyond the original input. The address space must hold 3m + 2 + n + max(3,k) cells. The result reuses the start of the copy. [A path check](../../../Tests/Cut/Uniform/Cuts.lean) supplies vertices 1 and 0 in that order, obtaining (1, 2, 1/2) in at most 179 instructions.

### Execution on the controller's tapes

[RAM.reference](Reference/Policy.lean) includes [Game.SingletonCalls](Game/SingletonCalls.lean) for the singleton policy. [Game.verified](Game/MeasuredWork.lean) covers the conditional fast policy. Each theorem links actual calls on the rounded tapes to the same engine and output used by the probability statement.

* [Owners.build](SparseTests/Owners/Work.lean) takes the edge endpoints and the optional owner of each vertex at each of $k$ levels. It produces both packed membership arrays in the reference order in at most $34m(k+1)+7z+38$ instructions including halt for $z$ emitted pairs. This one-time pass is separate from the calls.
* [Game.Calls](Game/FrameWork.lean) computes the prices from weights and the raw membership stream. On a hit it sorts and chooses the [first strict break](Sweep/FirstReplay.lean) in the reference order. On a miss it computes [the median sketches and new weights](SparseTests/RAM/FastWork.lean). Empty slots execute no program.
* [Game.Exact](Game/ExactWork.lean) adds dense executions using the supplied plan's walk rates. [Tape.first_time](Spectral/PowerTrial.lean) stops at the first successful energy test or the iteration cap. [Tape.samples_time](Trials/SampleSketch.lean) solves all probe rows with a shared inverse only on a miss. The instruction total includes halt for each invocation. The near-linear bound in `Game.verified` covers pricing and postprocessing with solver outputs supplied. The dense bound pays separately for computing them.
* On completion [RAM.compared](Reference/Policy.lean) returns the better indicator under the original capacities in at most $34m+26n+81$ instructions, keeping the candidate on ties.

These bounds sum separately initialized programs. The engine supplies the plan at each reached state. The owner table, rounded draws, plan parameters, candidate indicators and placement of inputs between calls are explicit boundaries. The proofs do not assign an instruction count to arbitrary Lean functions producing plans or assume unit-cost instructions for real logarithms, square roots or continuous random draws. The conditional block model below retains its setup, routing and solver hypotheses.

## Graph and approximation ratio

Let a finite, connected, loop-free undirected graph have positive real edge capacities, $n \ge 2$ vertices and $m$ edges. Choose an arbitrary orientation for each edge. The code uses duplicate-free lists enumerating the vertex and edge types. A `Side` is a duplicate-free list of vertices with strictly positive smaller-side size. Define

$$
b(S)=\min(|S|,n-|S|),\qquad
\phi(S)=\frac{u(\delta S)}{b(S)},\qquad
\sigma(S)=\frac{n u(\delta S)}{|S|(n-|S|)}.
$$

Here $\sigma$ is the uniform sparsity with demand $1/n$ per unordered pair. Lean proves $\phi\le\sigma\le 2\phi$. Changing the common demand by a positive factor leaves approximation ratios unchanged.

Assume $m\le n^2$. This holds for simple graphs. The code also permits parallel edges within the size bound. Preprocessing a general graph to these hypotheses is outside the theorem.

The comparison used by the game is equation (7) of the notes. For every target cut $S$ and every zero-sum scalar demand $d$, **some** test cut $U$ satisfies

$$
\frac{|d(S)|}{u(\delta S)}\le K\frac{|d(U)|}{u(\delta U)}.
$$

The witness $U$ may depend on $d$ and $S$. This is `CutCertificate.Covers`. The proof of `Start.comparison` rescales the centered indicator to obtain the starting bound $H_0\le K\,\mathrm{OPT}$.

With $A=3\sqrt{\log(2n)}$, set $C=(1+n^{-3})\,8528 A$. After clipping and comparison with the fallback cut in the original graph, `RealCut.Accurate` means that the returned cut $Z$ satisfies **simultaneously** for every nontrivial $S$

$$
\phi(Z)\le C\phi(S),\qquad \sigma(Z)\le 2C\sigma(S).
$$

The constants are loose. The noisy update gives capped score 258. The proof uses $\sqrt{258}\le17$ and $16(17+2\cdot258)=8528$. The extra $1+n^{-3}$ is the clipping loss.

## How the probability proof works

For a game parameter $K_g$, let $N$ count all tests, including the individual edge tests. A sweep halves the incumbent without resetting the weights or consuming an update. An update consumes one label. The cap in `Observed.limit` is

$$
L=\lceil K_g^2\log(2N)\rceil+\lfloor\log_2 K_g\rfloor.
$$

1. **Fix the walk before sampling.** The Gaussian power test uses a centered unit direction witnessing a small gap. The Gaussian projection bound and Markov's inequality control a miss. For an edge, stability makes the measured drop a multiple of a standard Cauchy variable. The proof controls the two tails of the sample median separately. Edges may share probes.
2. **Construct the sampling law.** [Analysis/Cauchy/Density.lean](Analysis/Theory/Cauchy/Density.lean) constructs the distribution from its density. [Analysis/Cauchy/Fourier.lean](Analysis/Theory/Cauchy/Fourier.lean) and [Analysis/Cauchy/InverseLaw.lean](Analysis/Theory/Cauchy/InverseLaw.lean) use Fourier inversion to prove the characteristic function. [Experiment/Draws.lean](Experiment/Theory/Draws.lean) builds the independent product tape. `Cauchy.standard` discharges the scalar specification.
3. **Construct a causal policy.** The state at index $k$ depends only on draws with larger indices. The tape counts down. The controller in [Trials/Tape.lean](Trials/Theory/Tape.lean) takes the first successful power test, sweeps by sorting events and otherwise updates from the probe medians. It may time out. [Trials/Snapped.lean](Trials/Theory/Snapped.lean) rounds the draws before solving. The rounding error fits the residual tolerances on the original tape. Every finite rounded tape has countable range, so even the classically selected solver witnesses lead to a measurable output.
4. **Bound all failures.** [Trials/TapeRisk.lean](Trials/Theory/TapeRisk.lean) resamples one coordinate at a time and integrates backward. With $J$ power solves, $q$ probes and $2^J B+4^J(4\tau)\le3^J a$, the per-call bound is $a+n/B^2+2m\exp(-q/18)$. On the good events the persistent game finishes within $L$. The final comparison with the fallback uses the original capacities.

For integer parameters $d\ge1$ and $c\ge0$, write $b=1+\lfloor\log_2 n\rfloor$, $P=b^d$, $H=3d+c+4$ and $r=Hb$. The schedule fixes $J=6r$, $q=72r$, $\tau=2^{-(7r+3)}$ and $a=2^{-r}$. An oversized input has some relevant coordinate larger than $2^{5r}$ in absolute value. The combined probability of an oversized input, timeout or loss of either approximation guarantee is at most $n^{-c}$. On the good event each grid code has magnitude at most $2^{54r+1}$.

## What the work bound counts

The fast result takes a clipping certificate, a nonempty family of parts from at most $P$ partition levels and `Routing.Routes` on the rounded integer graph with $2K\le P$. The routing condition says every zero-sum demand respecting the test bounds admits a flow of congestion at most $K$. Rounding doubles the game parameter to $K_g=2K$. A certificate exists by `Clipping.exists_certificate`. Efficient construction of the certificate and the family is part of setup.

| Item | Bound for the fast controller |
|---|---|
| Outer calls | $5P^3$ |
| SDD solves | $400HP^4$ |
| Setup allowance and allowance for each solve | $(n+m)P$ each |
| Total charged work on every tape | $30000H^2mP^5$ |

The model is explicit in [Complexity/Model.lean](Complexity/Theory/Model.lean) and [Game/Metered.lean](Game/Theory/Metered.lean). A frame records a sweep or update with the numerical results of the solves. The model charges the actual sparse incidences, sorting comparisons, event visits and number of systems in that branch. It uses fixed blocks for local arithmetic, sampling and passes over the data. [Experiment/MatchTurn.lean](Experiment/Theory/MatchTurn.lean) proves the measured state changes, tie breaking and returned vertex list agree with the reference controller. The Lean evaluator itself can do much more work than the model charges.

The slower reference uses $K_g=1+2m^2n^7$. With setup and each solve charged at most $(n+m)n^{13}$, the checked bounds are $400(43+c)n^{52}$ systems and $10000(43+c)^2(n+m)n^{65}$ blocks. These coarse exponents make the dependencies explicit.

## From expected solver time to a tail bound

[Solver/VerifySolve.lean](Solver/Theory/VerifySolve.lean) checks the residual criterion before recentering. Given conditional mean time at most $F>0$ and probability at least $3/4$ of meeting the requested accuracy, a time limit of $4F$ and a residual check reject with probability at most $1/2$. The two failure modes may be correlated. [Trials/Retries.lean](Trials/Theory/Retries.lean) assumes the same bounds on the event of reaching each retry. For $Q$ solve slots and $k$ trials per slot, exhaustion has probability at most $Q2^{-k}$. `Retry.attempts` chooses $k$ logarithmic in $n$ for fixed $d,c$. `Retry.overhead` bounds the additional charged work, including verification and unused slots.

[SparseTests/Union.lean](SparseTests/Theory/Union.lean) checks that one good family suffices in a union and that the level counts add. `Work.capped` uses exponent $c+2$ separately for the cut analysis, setup failure and exhausted solves, leaving total failure at most $n^{-c}$. It takes a fixed valid layout and routing guarantee. An implementation must also supply the stated setup and conditional trial bounds, a measurable failure event, causality and a valid trace when these components succeed. It need not provide a trace on aborted runs.

## Scope and remaining obligations

- The reference construction is mathematical and uses classical choice, real arithmetic and exact solves on rounded inputs. It supplies its own policy and probability law. The project does not extract executable near-linear software.
- [Work.generated](Reference/Theory/Generated.lean) supplies the fast theorem with a random hierarchy, with separate preparation and controller failure bounds. A second construction supplies the family from [Work.hierarchy](Reference/Theory/BottomUp.lean). The [setup bound](Reference/Theory/Setup.lean) charges randomized construction under explicit fair-flow, local processing and remaining setup prices. See the [paper and proof map](../../../docs/CONGESTION.md).
- [Solver/RateWalk.lean](Solver/Theory/RateWalk.lean) and [Rounding/Precision.lean](Rounding/Theory/Precision.lean) turn relative energy guarantees into legal rates and residuals. For $p\ge b$ and right-hand side norm at most $2^{pj}$, the sufficient relative accuracy in the stated systems is $2^{-p(92+j)}$. [The sampled program](Solver/PaperSolve.lean) meets these tolerances on individual systems. The adaptive trace still needs a conditional sampling law, a timeout mechanism and composition with the other RAM kernels.
- The model assumes unit-cost scalar operations and ideal real samples. Bounds on input codes and solver tolerances do not establish total bit complexity or provide a finite-bit sampler.

## Build and audit

Use the [repository setup](../../../README.md#build-and-audit) with Lean and Mathlib `v4.37.0`. Run these commands from the project root.

```sh
lake build Algorithms.Cut.Uniform
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean Cut
```

The first command builds the uniform entry point and its dependencies. The default build includes all libraries needed by [Audit.lean](../../../Audit.lean). The audit checks source coverage and rejects transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](../../../Replay.lean) rechecks both cut variants and their local dependencies in a fresh kernel environment.

[Tests.Cut.Uniform.Cuts](../../../Tests/Cut/Uniform/Cuts.lean) reuses the repository's path and parallel-edge examples to check list conversion, scores and the path's instruction budget.

## A guide to the files

| Topic | Main declarations |
|---|---|
| Finite linear systems and walk kernel | `Rates.solve`, `Network.exists_resolvent`, `Network.symmetric`, `Network.positive_definite` |
| Rates, residuals and occupation | `Rates.of_residual`, `Rates.floor_all`, `RateGlue.build`, `WalkChoice.valid`, `UniformCut.exists_walk` |
| Information bound | `ExactEntropy.pinsker`, `ExactEntropy.row`, `ExactEntropy.price`, `UniformCut.priced` |
| Slow walk and sweep | `Ground.bound`, `Sweep.coarea`, `Sweep.finite_grid`, `Slow.cheap_at`, `Sides.good_side` |
| Escape, currents and prices | `Escape.fast_bound`, `Current.concrete`, `Weights.regret`, `Game.capped`, `CutCertificate.certificate` |
| Scale and initialization | `Start.initial`, `Persistent.Run.extract`, `Persistent.persistent`, `RealCut.single_game` |
| Preprocessing and transfer | `Clipping.exists_certificate`, `Clipping.transfer`, `Routing.clipped`, `RealCut.singleton_cover` |
| Real-number guarantees | `RealCut.from_routing`, `RealCut.reference_game`, `RealCut.pair_comparison` |
| Spectral and probe analysis | `RealCut.slow_eigenvector`, `RealCut.gaussian_sweep`, `RealCut.cauchy_projection`, `RealCut.cauchy_sketch`, `Concentration.estimate_failure` |
| Whole numerical run | `Observed.safe_run`, `Observed.replay`, `Observed.one_call`, `Observed.sampled` |
