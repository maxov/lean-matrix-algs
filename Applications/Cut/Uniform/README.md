# Uniform sparsest cut by pricing random walks

Start with [RAM.Fixed.verified_simple](Fixed/Verified.lean). For the edge-list graphs described below, Lean proves an $O(\sqrt{\log n})$ approximation with failure probability at most $n^{-3}$. One [program](Fixed/Program.lean) with a fixed number of registers serves every eligible input across all dimensions. The program reads the weighted edges, constructs a hierarchy, plays the adaptive game and returns a pointer to the winning mask. A timeout, a fault or a mask without the guarantee counts as failure.

```lean
import Applications.Cut.Uniform
open UniformCut

#check RAM.Fixed.verified_simple
#check RAM.Fixed.verified
#check RAM.Fixed.Correct
#check RAM.Fixed.Answer
#check RAM.Fixed.clock_bound
#check RAM.Family.verified_simple
#check RAM.Family.verified
#check RAM.Family.correct
#check RAM.Family.program_length
#check RAM.Family.word_width
#check RAM.Hierarchy.complete
#check RAM.preprocess_run
#check RAM.Hierarchy.build
#check RAM.Hierarchy.numerical
#check RAM.Hierarchy.firstTurn
#check RAM.numerical
#check RAM.Numerical.risk
#check RAM.priced
#check RAM.FromRows
#check RAM.RateLoop.call
#check RAM.PricedState.schedule
```

| Question | Declaration | What Lean checks |
|---|---|---|
| Which output has the guarantee? | [RAM.Numerical.controller](Game/NumericalRisk.lean) | The output of [Numerical.step](Game/NumericalRun.lean) iterated to the turn cap. For a valid layout and routing family the probability of timeout or a bad cut is at most $3n^{-c}$. |
| How do the actual partition rows enter the game? | [RAM.online](Reference/Online.lean) | A successful exit supplies the rows, sparse packing input and routing bound. Faults and timeouts count as failures. The theorem covers both the continuous and finite-bit reference laws. |
| What does the checked solver buy us? | [RAM.RateLoop.call](Solver/RateCall.lean) | From legal mixed prices and scaling, the rate and walk solves certify the sweep and update branches with failure at most $(\mathrm{iters}+1)4/k$. |
| Do we obtain an approximation without a routing oracle? | [Work.reference](Reference/Theory/Results.lean) | For each input graph and each natural $c$, one causal policy on all tapes has failure probability at most $n^{-c}$. It uses singleton cuts and at most $5n^{39}$ outer calls. |
| How much does that policy cost? | [Work.reference_measured](Reference/Theory/SingleWork.lean) | Under polynomial prices for setup and each solve, a polynomial work bound holds on every tape. |
| How does randomized preparation affect the final guarantee? | [RAM.generated](Reference/Generated.lean) | With b = 12 bits(n), the combined failure bound is 2⁻ᵇ + n⁻ᶜ. The controller uses the generated family on every preparation tape. On successful preparation, the same theorem supplies [construction traces](../../../Algorithms/Graph/Congestion/Construction.lean) under the stated prices. |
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

Use [`Applications.Cut.Uniform.LocalSearch.Theory.Minimum`](LocalSearch/Theory/Minimum.lean) for the mathematics or [`Applications.Cut.Uniform.LocalSearch.Work`](LocalSearch/Work.lean) for the [callable implementation](../../../Tests/Cut/Uniform/LocalSearch.lean). See the [topic index](../../../docs/TOPICS.md#sparsest-cut) for the other routes.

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
| [RAM.sampled_solve](Solver/Sampled.lean) | Build the projected factor from the graph, shifts and exact-real tickets, then query it. The [builder](../../../Algorithms/Laplacian/Factor/Storage/Builder.lean) charges the actual elimination path. Accuracy requires small total perturbation. [A singleton check](../../../Tests/Cut/Uniform/Sampled.lean) proves accuracy for every tape. |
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

For [Fixed.verified_simple](Fixed/Verified.lean), assume [Graph.NoParallelEdges](../../../Algorithms/Graph/Basic/Theory/Parallel.lean). Each unordered vertex pair occurs at most once, even if two edges have opposite orientations or different weights. Together with loop-freeness this gives $m\le\binom{n}{2}\le n^2$ automatically.

For multigraphs, `Fixed.verified` accepts parallel edges under the explicit bound $m\le n^2$. Both theorems concern the same program. It does not merge duplicate edges.

The comparison used by the game is equation (7) of the notes. For every target cut $S$ and every zero-sum scalar demand $d$, **some** test cut $U$ satisfies

$$
\frac{|d(S)|}{u(\delta S)}\le K\frac{|d(U)|}{u(\delta U)}.
$$

The witness $U$ may depend on $d$ and $S$. This is `CutCertificate.Covers`. The proof of `Start.comparison` rescales the centered indicator to obtain the starting bound $H_0\le K\,\mathrm{OPT}$.

Write $b=1+\lfloor\log_2 n\rfloor$. The [arithmetic parameters](Analysis/Theory/Parameters.lean) are $\ell=7b/10$ and $A=(\lfloor38\sqrt b\rfloor+1)/16$. Lean proves $\log n\le\ell$, $8\ell\le A^2$ and $A\le 3\sqrt{\log(2n)}$. Set $C=(1+n^{-3})\,8528 A$. After clipping and comparison with the fallback cut in the original graph, `RealCut.Accurate` means that the returned cut $Z$ satisfies **simultaneously** for every nontrivial $S$

$$
\phi(Z)\le C\phi(S),\qquad \sigma(Z)\le 2C\sigma(S).
$$

The constants are loose. The noisy update gives capped score 258. The proof uses $\sqrt{258}\le17$ and $16(17+2\cdot258)=8528$. The extra $1+n^{-3}$ is the clipping loss.

## How the probability proof works

For a game parameter $K_g$, let $N$ count all tests, including the individual edge tests. A sweep halves the incumbent without resetting the weights or consuming an update. An update consumes one label. The cap in `Observed.limit` is

$$
L=\lceil K_g^2\lceil\log_2(2N)\rceil\rceil+\lfloor\log_2 K_g\rfloor.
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

## From the online hierarchy to a cut

1. [RAM.preprocess_run](Rounding/Run.lean) starts at the original weighted graph. A [descending Kruskal scan](../../../Algorithms/Graph/Connectivity/Search.lean) finds the last successful union. A second scan uses only strictly heavier edges and writes the component of the first physical vertex as the fallback mask. This agrees with the [threshold certificate](Rounding/Theory/Bottleneck.lean), including ties. The [capacity pass](Rounding/Pass.lean) saves clipped capacities separately and replaces the working weights with rounded ones. Standalone preprocessing takes at most $15+512(n+m)\,\mathrm{bits}(n)$ instructions through halt.
2. [RAM.Hierarchy.build](Reference/Hierarchy.lean) runs the preceding work, the [online hierarchy](../../../Algorithms/Graph/FairFlow/Pipeline.lean), and [owner packing](Routing/PackRows.lean) on one memory. [Row histograms](../../../Algorithms/Matrix/Indexed/RowHistogram.lean) count the occurrences of each label at each level. A [rank scan](../../../Algorithms/Structures/Traversal/Rank.lean) numbers exactly the groups with counts strictly between zero and $n$. [Routing.Partitions.number_rows](Routing/OwnerRows.lean) proves agreement with the numbering used for routing. [Owners.choose_spec](SparseTests/Owners/Incumbent.lean) counts each side using the owner labels and sums its clipped boundary weights using the packed coordinates. It divides by the smaller side size and returns the first minimum in register 8. The machine keeps its expansion in register 19 and [recovers the indicator](SparseTests/Owners/Mask.lean) in the old score buffer. Registers 17 and 18 retain the test count and the coordinate pointer. [Pricing.first_spec](SparseTests/Pricing/First.lean) initializes a unit weight for every edge and test. It copies the weights, clipped capacities and coordinates into a private pricing region. The fallback mask, original graph, clipped capacities and unnormalized weights remain available. Register 3 points to the price vector.
3. [Grid.sample](Trials/Theory/Finite.lean) replaces the rounded Gaussian and Cauchy tape by a fixed number of fair bits. For $L$ draws at precision $r$ the budget is $(54r+3)n(1+72r)L+a+1$ bits. The additional failure probability is at most $2^{-a}$. The [finite observation lemma](../../../Foundations/Probability/Observation.lean) uses exact probabilities for the full buffer.
4. [RAM.priced](Reference/Deadline.lean) takes $c=5$, $d=820$ and $a=5\,\mathrm{bits}(n)$. The reference failure bound plus an allowance of $n^{-5}$ for solver failures is at most $n^{-3}$. The exponent $d$ absorbs explicit constants in the work bounds, including [the deadline per solve](Reference/Deadline.lean). The reference engine still uses exact solves.

## Numerical calls

[RAM.Adaptive.solves](Solver/Adaptive.lean) gives an adaptive sequence of $Q$ legal requests a joint failure bound of $n^{-c}$ with $k=4Qn^c$. Each request selects its own elimination supply law. [RAM.runChecked](Solver/Clocked.lean) uses the [bounded interpreter](../../../Computation/RAM/ClockSlice.lean) and [decodes the accepted vector](../../../Algorithms/Laplacian/Solve/Refinement/Decode.lean). A fault, timeout or negative verdict returns no vector.

[RAM.binary_checked](Solver/Stream.lean) runs the [fair-bit generator](../../../Algorithms/Laplacian/Variants/Grid/Shifted.lean) followed by a [fixed 25-register program](../../../Algorithms/Laplacian/Variants/Grid/Checked.lean). The consumer decodes the compact buffer, builds the factor, refines the solution and returns the vector and residual verdict. The $4/k$ failure bound covers spectral error, excess draws, excess scans and finite-grid rounding. [RAM.stream_eq](Solver/Stream.lean) identifies the decoded output with the indexed call on the same successful buffer. [RAM.stream_width and RAM.ticket_and_solve](Reference/Tickets.lean) give the width and time budgets at the cut algorithm's precision.

[RAM.RateLoop.call](Solver/RateCall.lean) starts from the price, scaling and degree equations. The [occupation iteration](Solver/RateLoop.lean) takes rounded square roots of the returned vectors to form the next diagonal. The resulting rates fix the walk system. Its success guarantee holds simultaneously for all bounded right-hand sides, so one new supply suffices for the whole [power iteration and probe batch](Solver/WalkCall.lean). The proof covers both exact ticket bins and the finite binary grid. It covers every sweep hit and supplies miss and median certificates when all tests fail.

[RAM.PricedState.turn](Solver/PricedState.lean) derives those equations from the live weights, incumbent and sparse price pass. [RAM.PricedState.schedule](Solver/Schedule.lean) applies this to the owner layout in `RAM.FromRows`. The bound $N(\mathrm{iters}+1)\le Q$ counts distinct random supplies. Each walk supply can be reused for multiple solves. The theorem bounds the risk of a failed numerical certificate at any turn by $n^{-c}$ for every adaptive state transition. The controller remains responsible for choosing the correct transition.

[RAM.WalkCall.Branches.original](Solver/RoundedWalk.lean) handles the same rounded Gaussian and Cauchy inputs as the reference game. The grid contributes at most half the norm tolerance because $4n\le(n+1)^2$. The other half accommodates the checked solve. [Grid.transportMiss and Grid.transportBatch](Rounding/Theory/Transport.lean) transfer the certificates to the original draw while preserving the active median samples. The input norm bound follows from the existing oversized-draw test.

## Arithmetic on the machine

[Scales.spec](Rounding/Scales.lean) uses the vertex count to compute $\ell$ and $A$ in at most $200+15b$ instructions. [Counters](Rounding/Counters.lean) computes the label count, the first power of two strictly greater than $K_g$ by its exponent, and the number of rate solves. The real logarithm occurs in the analysis.

For a solve at $s$ bits of relative accuracy, [RateLoop.next_occupation](Solver/Occupation.lean) uses $4s+1$ bisections per entry. It overwrites the checked vector with lower dyadic square roots. [SDD.rate_rounded](Solver/Theory/RateRounding.lean) proves that squaring those entries yields an effective answer with relative energy error at most $2\cdot 2^{-s}$. [The precision bound](Rounding/Theory/Precision.lean) leaves this margin. At the game precision $p$ with $s=105p$, the pass takes at most $4000np$ instructions.

## Numerical controller

[RAM.Numerical.decideTurn](Game/Numerical.lean) reads the rates and checked solver results. It uses the first successful power test for a sorted sweep or computes medians and updates the weights. After the last update the incumbent stays fixed. [Numerical.replay](Game/NumericalRun.lean) proves that an entire sequence of successful transitions gives an observed trace, including the explicit timeout outcome.

Each turn draws the elimination supplies using the systems determined by the current state. The walk is fixed before a [fresh batch of independent coordinates](Trials/Theory/ProbeLaw.lean). The sampling error and the probability of an unsafe or oversized draw sum to at most $5/2^p$ at precision $p$. [Numerical.budget](Game/NumericalRisk.lean) combines this with the solve risk over all turns. [Numerical.risk](Game/NumericalRisk.lean) tests the actual returned side after comparison against the fallback.

[RAM.probe_source](Reference/ProbeBudget.lean) generates $n(1+72p)$ words of $59p+5$ bits each. The [decoder](Trials/Decoder/Run.lean) replaces them in place with one Gaussian row followed by $72p$ Cauchy rows. Each coordinate takes $54p+3$ bisections. The [CDF formulas](../../../Algorithms/Numerics/Approximation/CDF.lean) evaluate integrated power series with an absolute error of at most $2^{-(59p+5)}$. Only the true CDF needs to be monotone. Both machines halt within a [combined budget](Trials/Decoder/Cost.lean) of $10^{11}np^4$ instructions. The equality of expectations holds for any continuation that reads the resulting draw.

[RAM.numerical](Reference/Numerical.lean) charges one for a failed hierarchy and uses the numerical risk on each successful exit. It uses the finite binary solver law, $c=5$ and $d=820$. The overall bound follows from $1/(4n^3)+3/n^5\le 1/n^3$. [RAM.solverReservation_le](Reference/Numerical.lean) reserves the bit source and a full consumer deadline for every rate solve, power step and probe, including those skipped on early exits.

[RAM.Hierarchy.numerical](Reference/PreparedGame.lean) uses the partitions that produced the packed coordinates. [Board.physical](Game/Physical.lean) indexes the graph, clipped weights, fallback and all tests in memory order. It transports both approximation bounds back to the original vertices. [Live.first](Reference/Physical.lean) proves that the returned index is exactly the starting test of this game, including on ties. The [selection pass](SparseTests/Owners/Opening.lean) takes $4m+30q+13z+10kn+45$ instructions for $k$ levels, $q$ tests and $z$ packed entries. Saving the score and materializing the mask add $4n+13kn+16$ instructions. The theorem counts a failed setup at full loss and bounds the setup deadline through halt by $(n+m)\,\mathrm{bits}(n)^{820}$. The exponent absorbs explicit constants. The deadline includes initialization, pricing, rate assembly and writing the first request. The program halts before sampling solver tickets.

[Live.prices](Reference/Physical.lean) identifies the returned vector with the initial prices of the numerical game. On a later turn [Board.price](Game/Pricing.lean) takes the live weights of that turn. The [transfer](SparseTests/Pricing/Run.lean) and [private call](SparseTests/Pricing/Private.lean) together cost at most $7(m+q)+7m+14z+45+10(18(m+q)+13m+48z+70)+6$ instructions. This leaves every original weight available for the next update.

[Board.Ready](Reference/RateInputs.lean) places the scaled capacities, rate weights and half-degrees above the pricing region. [Assembly.preserve_spec](Solver/Assembly/Preserve.lean) keeps the test index, price pointer, score and existing arrays available in at most $257+15b+45m+12n$ instructions. [Board.Loaded](Reference/FirstRequest.lean) additionally records the complete input of the first checked solve, with the precision and residual threshold used by the numerical game. This takes at most $21m+38n+85$ more instructions, including initialization of the occupation vector. The [four-vertex example](../../../Tests/Cut/Uniform/OwnerRows.lean) checks both budgets.

[Assembly.request_spec](Solver/Assembly/Request.lean) handles any rate iteration. It replaces the occupation vector by its reciprocal and scales the degree vector to form the right-hand side. The [checked request writer](../../../Algorithms/Laplacian/Variants/Grid/Request.lean) uses the [seven-register record writer](../../../Computation/Record/Prefix.lean) to encode the graph, diagonal, right-hand side, precision, grid parameters and threshold. Its writes stop before the random pool.

[RAM.Hierarchy.firstTurn](Reference/FirstTurn.lean) replaces the setup halt with the [rate loop](Solver/Iterations.lean) using [Placed.extend](../../../Computation/Random/Online/Extend.lean). A [compact word table](../../../Computation/Random/Online/WordTable.lean) supplies each checked solve directly from one-bit queries. Each new diagonal depends on the preceding rounded output. The [conditional tape rule](../../../Computation/Random/Online/Tape.lean) accounts for that dependence. [Board.Rated](Reference/Rated.lean) identifies the final occupation vector in memory and preserves the incumbent, prices and graph arrays.

The [loop budget](Reference/RateBudget.lean) is $(n+m)\,\mathrm{bits}(n)^{105}$ instructions. The [walk-weight pass](Reference/WalkWeights.lean) uses the [unsigned incidence kernel](../../../Algorithms/Graph/Incidence/WeightedAt.lean) to multiply each edge weight by the sum of its endpoint occupations. The [joint sampler](Solver/Walk/Fresh.lean) draws the shared solver table before the independent probes. The [online decoder](Trials/Decoder/Online.lean) uses six of the nine sampling registers and 38 scratch cells. Including setup, sampling, power iteration, either branch and halt gives $(n+m)\,\mathrm{bits}(n)^{821}$. With probability at least $1-n^{-3}$ the program reaches that halt with a sound occupation vector, a solver supply valid for every bounded right-hand side and a safe probe batch. The [completed state](Reference/Branch.lean) agrees with the numerical game after one turn. [Pending.generate_spec](Reference/TurnInputs.lean) uses the same joint law as the numerical game. A timeout or fault counts as failure. The returned register still contains the initial index. Read the new cut from the incumbent mask.

[Walk.call_spec](Solver/Walk/Call.lean) accepts a new bounded right-hand side, writes a checked request and [restores the solver’s private copy](../../../Algorithms/Laplacian/Variants/Grid/Restore.lean) of the ticket table. This preserves the master copy, so every call agrees with the same numerical solve function. The call can be used by both the power iteration and the sketch loop.

[Sampled.power](Reference/Power.lean) copies and centers the Gaussian row. Each [power step](Solver/Walk/Step.lean) solves the shifted system, reads back the rounded vector and centers it in place. The [stopping test](Solver/Walk/Test.lean) computes the energy and squared norm of this vector using [resident arrays](../../../Algorithms/Graph/Incidence/Rayleigh.lean). It requires a positive norm and accepts equality. The [first-hit loop](Solver/Walk/Loop.lean) uses [scanUntil](../../../Computation/Algebraic/FirstHit.lean) to certify the failed tests before each solve. Only these reached inputs need a norm bound. The [budget](Reference/PowerBudget.lean) charges all $6p$ possible iterations and preserves the original joint failure allowance.

[Powered.sweep](Reference/Sweep.lean) uses scaled capacities and the first passing vector. The graph library [interleaves the edge columns](../../../Algorithms/Graph/Energy/Encode.lean), [runs the ordered sweep](../../../Algorithms/Graph/Sweep/Resident.lean) in the solver’s scratch region and copies its mask back. [Powered.choice](Reference/SweepChoice.lean) identifies the side with the numerical transition, including the tie rule.

[Powered.fast](Reference/Update.lean) runs on a miss. The [probe loop](Solver/Walk/Batch.lean) reads each Cauchy row, reuses the walk solve function and stores one column of edge samples. [Upper medians](../../../Algorithms/Matrix/Order/MedianAt.lean) feed the [weight update](SparseTests/Pricing/Update.lean). The [rational quality parameter](../../../Algorithms/Graph/Congestion/Quality.lean) is exact. The number of tests is read at runtime. The [persistent state](Reference/Position.lean) records the cut, weights, packed tests, fallback and both capacity arrays. The [turn budget](Reference/BranchBudget.lean) charges the more expensive of the two branches.

## From the first turn to the returned mask

[Playing.run](Reference/Controller.lean) uses the [adaptive loop rule](../../../Computation/Random/Online/AdaptiveLoop.lean). The [initial count](Reference/Countdown.lean) comes from the number of edges, the number of packed tests and the hierarchy quality. A sweep preserves the count. A weight update consumes one label. When labels remain, [Position.reprice](Reference/Reprice.lean) scores the current side, computes prices and assembles the next solver request. The trace theorem rules out exhausting the proof budget while labels remain.

[Position.compare](Reference/Decide.lean) uses the [resident graph scorer](../../../Algorithms/Graph/Cut/Resident.lean) twice with the original capacities. It retains the incumbent on ties. Register 8 returns the address of the selected mask. [Hierarchy.Answer](Reference/Answer.lean) relates its cells to a valid side in the input vertex order and gives both approximation bounds against every valid side.

[Hierarchy.complete](Reference/Complete.lean) verifies a branch specialized to the capacity scale. The [sign phase](../../../Algorithms/Graph/FairFlow/SignPhase.lean) reads that scale from the normalized graph. All clipped capacities are positive, so the [compiler](../../../Algorithms/Graph/FairFlow/Compiler.lean) can use the full edge set. The [selector](../../../Computation/Random/Online/Dispatch.lean) enters the matching branch. [Family.correct](Family/Run.lean) uses the common deadline $(n+m)\,\mathrm{bits}(n)^{2594}$ and at most nine extra workspace cells beyond the deadline bound. The exponents are conservative bounds in the exact-real RAM model.

## One program for all dimensions

[Fixed.verified_simple](Fixed/Verified.lean) chooses the register count, instruction list and constants $D,k$ before quantifying over $n,m$ and the graph. The exact-real RAM uses only fair bits. Write $b=1+\lfloor\log_2 n\rfloor$. The machine has $Db$-bit words. The [deadline](Fixed/Resources.lean) $t$ and workspace bound satisfy $t+9\le(n+m)b^{2k+2599}$. The word width and deadline depend on input size and are supplied by the execution model. The theorem proves existence of a fixed instruction list. It does not extract a binary.

1. The [dimension reader](../../../Algorithms/Graph/Incidence/Dimensions.lean) loads $m,n$ from the original edge list. The [first block](Fixed/Stages.lean) computes the workspace offset, preprocesses the capacities and samples the hierarchy signs.
2. The program copies the measured scale into a register. One [hierarchy builder](../../../Algorithms/Graph/FairFlow/Parameters/Builder.lean) accepts this value at runtime. The [controller](Fixed/Controller.lean) uses a [counted loop](Solver/Fixed/Rate.lean) for the varying number of rate solves.
3. The [linking proof](Fixed/Link.lean) composes the two [reference guarantees](Fixed/Reference.lean) and charges the simulation overhead. [Fixed.Correct](Fixed/Verified.lean) bounds failure for the mask addressed by the actual halt result, with timeouts and faults charged at full loss.

The [parameter compiler](../../../Computation/Parameters.lean) and [online simulation](../../../Computation/Random/Online/Simulation/) are independent of the cut algorithm. They preserve the risk bound while allowing extra instructions for parameter evaluation.

## Dimension-indexed reference programs

[Family.verified_simple](Family/Bounds.lean) puts the approximation, failure and resource guarantees together. Write $b=1+\lfloor\log_2 n\rfloor$. Two constants independent of the dimensions and edge weights bound the emitted program length by $C b^2$ instructions and the address width by $D b$ bits. The instruction count includes the halt. Field cells still store exact real numbers.

The selector has $13b+1$ branches. Each [branch](Family/Sizes.lean) contains at most $b$ unrolled [rate calls](Family/PlaySize.lean). The hierarchy builder, adaptive turns, power iterations and probe batches use runtime loops. The [exchange compiler](../../../Computation/Storage/Exchange/Size.lean) preserves instruction count when a memory region moves.

The [hierarchy](Family/Storage.lean) and [numerical buffers](Family/Workspace.lean) use polynomial address ranges. The program reserves the maximum across the possible scales because only one branch runs. The [growth lemmas](../../../Computation/RAM/Growth.lean) convert the resulting bound on the largest address into the word-width bound.

## Build and audit

Use the [repository setup](../../../README.md#build-and-audit) with Lean and Mathlib `v4.37.0`. Run these commands from the project root.

```sh
lake build Applications.Cut.Uniform
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean Cut
```

The first command builds the uniform entry point and its dependencies. The default build includes all libraries needed by [Audit.lean](../../../Audit.lean). The audit checks source coverage and rejects transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](../../../Replay.lean) rechecks both cut variants and their local dependencies in a fresh kernel environment.

[The fixed-program regression](../../../Tests/Cut/Uniform/Fixed.lean) checks that a single instruction list gives the failure bound at all dimensions. [Preprocessing tests](../../../Tests/Cut/Uniform/Preprocess.lean) cover tied edges on a path and specialize the full program’s failure bound to $1/64$ on that graph. [Owner tests](../../../Tests/Cut/Uniform/OwnerRows.lean) exercise a full block, unused labels and repeated levels.

[Tests.Cut.Uniform.Cuts](../../../Tests/Cut/Uniform/Cuts.lean) reuses the repository's path and parallel-edge examples to check list conversion, scores and the path's instruction budget.

[The online regressions](../../../Tests/Cut/Uniform/Online.lean) check tied parallel edges, signed tape codes, the deadline and checked-vector decoding.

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
