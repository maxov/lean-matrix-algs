# GraphAlgorithms

`import GraphAlgorithms` provides the weighted graph definitions and verified programs on CSLib Frontier's exact-real RAM. The graph has n vertices and m stored edges. Each edge has two endpoints and a nonnegative real weight. Parallel edges count separately, loops contribute zero to energy, and the vertex vector includes isolated vertices.

See the [topic index](../docs/TOPICS.md#graph-algorithms) for focused imports. [Core.Basic](../AlgorithmMath/Graph/Core/Basic.lean), [Cut.Basic](../AlgorithmMath/Graph/Cut/Basic.lean) and [Energy.Basic](../AlgorithmMath/Graph/Energy/Basic.lean) contain the mathematical definitions. The [edge scan](Energy/Scan.lean) feeds the [energy and capacity API](Energy/Work.lean).

| Mathematical function | Theorem | Instructions including halt |
| --- | --- | --- |
| ∑ Rᵢ fᵢ² | [`flowEnergy_work`](Energy/Flow.lean) | ≤ 10m + 11 |
| Oriented incidence Bx | [`Edges.incidence_work`](Edges/Incidence.lean) | ≤ 14m + 22 |
| Transposed incidence Bᵀy | [`Edges.transpose_work`](Edges/Transpose.lean) | ≤ 4n + 23m + 29 |
| Weighted degree | [`Edges.degree_work`](Edges/Degree.lean) | ≤ 4n + 22m + 26 |
| Laplacian Lx | [`Edges.lap_work`](Edges/Laplacian.lean) | ≤ 4n + 38m + 29 |
| (x + y)ᵀL(x + y) | [`EnergySum.work`](Energy/Sum.lean) | ≤ 23n + 38m + 49 |
| xᵀLx | [`energy_work`](Energy/Work.lean) | ≤ 17m + 12 |
| Boundary capacity of a cut | [`Cut.capacity_work`](Energy/Work.lean) | ≤ 17m + 12 |
| Capacity, smaller side size and expansion | [`Cut.score_work`](Cut/Score.lean) | ≤ 17m + 6n + 25 |

[Flow energy](Energy/Flow.lean) uses the 24-register vector layout with two length-prefixed lists. The first contains resistances and the second contains signed flows. The [reduction](../MatrixKernels/Vector/Dot.lean) reads each pair once. It accepts zero resistances and needs no graph endpoints. Only the final scalar store changes memory.

The graph energy and cut programs share the 24-register file and tagged memory of the matrix kernels. The input occupies 3m + n + 2 cells in order, starting at address zero. It contains m, the triples (source, destination, weight), n and the n vector values. The entire encoding must fit. For a cut, the vector is the supplied zero-one membership indicator. The [list-input program](../SparsestCut/Uniform/Score/List.lean) also pays for constructing the indicator.

## Source map

| Task | Where to look |
|---|---|
| Define a graph or a cut | [Graph](../AlgorithmMath/Graph/Core/) contains weighted graph laws. See [Energy](Energy/) for quadratic forms, [Cut](Cut/) for capacity and scoring, and [Sweep](Sweep/) for threshold selection. |
| Bound factor size on every run | [Low.Paper](Sampled/Online/Low/Paper.lean) proves Kyng–Sachdeva Appendix B with a quadratic confidence dependence for high-probability word time. [Guide](../docs/EXACT_RANDOMNESS.md#appendix-b-and-the-low-degree-builder). |
| Solve a Laplacian with generated randomness | [Online.Paper](Sampled/Online/Paper.lean) covers exact and bounded execution. [Complexity](Sampled/Online/Complexity.lean) gives word and bit costs in matrix nonzeros. [Guide](../docs/EXACT_RANDOMNESS.md). |
| Apply or assemble the Laplacian | [Edges](Edges/) applies sparse operators, [LapMatrix](LapMatrix/) builds a flat matrix and [Coalesce](Coalesce/) combines parallel edges. |
| Solve and query | [Solver](Solver/) exposes prepared corrections. [Refinement](Refinement/) applies factors and verifies residuals. [Smoothing](Smoothing/) implements gradient descent. |
| Compute electrical responses | See [walks and loads](../AlgorithmMath/Graph/Electrical/) for the theory. [Electrical](Electrical/) contains [power iteration](Electrical/Power/) and [probe tables](Electrical/Probe/). [Examples](../AlgorithmMath/Graph/Examples/) includes exact path voltages. |
| Eliminate exactly | The [factorization laws](../AlgorithmMath/Graph/Schur/) support [factor queries](Schur/). [Schur.Machine](Schur/Machine/) builds and applies a factor. |
| Analyze random elimination | [Quantile](Quantile/) and [Clique](Clique/) implement draws. [Elimination](Elimination/) implements the [random process](../AlgorithmMath/Graph/Elimination/). [Concentration](../AlgorithmMath/Graph/Concentration/) controls the error. [Incidence](Incidence/) connects the [ticket law](../AlgorithmMath/Graph/Incidence/) to [stored rows](Incidence/Rows/). |
| Trace the sampled solver | Open [Sampled](Sampled/) at [Certified](Sampled/Certified.lean). Follow [setup](Sampled/Setup/), [one pivot](Sampled/Step/), [output packing](Sampled/Output/) and the [checked solve](Sampled/Solve/). |

[Mathematics](../AlgorithmMath/Graph.lean) · [Public root](../GraphAlgorithms.lean) · [Tests](../AlgorithmTests/Graph/) · [Project index](../docs/TOPICS.md)

## Stored graph operators

[Solver.ShiftedLaplacian](Solver/ShiftedLaplacian.lean) instantiates the same normal equation code as the coordinate-list example with an implicit incidence matrix and its transpose. It stores the graph once and the diagonal weights separately. It computes (L + μI)x at a query price of 54m + 36n + 241. With a diagonal preconditioner the assembled solver takes at most 23 + k(54m + 67n + 278) instructions. The action and bound follow from the operator laws.

[The 24-register operators](Edges/Layout.lean) read three length-prefixed arrays of source indices, target indices and weights. They use the supplied edge order. The [application layout](../MatrixKernels/Operator/Application.lean) puts the output dimension first, followed by the length-prefixed operand and the graph block prefixed by its cell count. It writes a length-prefixed answer after the input and needs space for the one-past pointer. The word bound includes the full layout, even when the work for Bx depends only on the number of edges. Degree computation uses the three arrays followed by n and reuses n as the output header. It reads the weight array twice.

[Edges.Laplacian](Edges/Laplacian.lean) clears one output vector and accumulates the two endpoint contributions. A self-loop adds its weight twice to the degree. Its two signed contributions cancel for the transposed incidence, and its flux is zero for the Laplacian. `Edges.simple_spec` specializes the Laplacian to a Mathlib simple graph when the adjacency matrices agree. [Assembled checks](../AlgorithmTests/Graph/Edges.lean) verify parallel edges, an isolated vertex, a loop and an edgeless graph.

## Reusing an implementation

[The graph identity](../AlgorithmMath/Graph/Core/Basic.lean) rewrites xᵀLx as a sum over edges. [The cut identity](../AlgorithmMath/Graph/Cut/Basic.lean) specializes the same expression to capacity. The [view rule](../RAMLib/Algebraic/Function.lean) then reuses the energy bound without changing the machine input or output.

```lean
import GraphAlgorithms.Energy.Work
open GraphAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO (fun a : Cut.Instance => a.graph.energy (Cut.indicator a.side))
    (· + 1) Cut.Instance.m := by
  simp_rw [Cut.energy_eq_capacity]
  exact Cut.capacity_work
```

For a full score, [a second scan](Cut/Balance.lean) counts the selected vertices. [The final block](Cut/Score.lean) compares that count with its complement and proves the smaller size positive before dividing. `Cut.Instance.valid` excludes empty and full sides. `Cut.score_spec` permits writes only at addresses 0, 1 and 2, which receive capacity, balance encoded as a real and expansion. `Cut.score_run` includes assembly and halt. [The checks](../AlgorithmTests/Graph/Edges.lean) cover both comparison paths, parallel edges, a self-loop, an edgeless graph and rejection of improper cuts.

[UniformCut](../AlgorithmMath/UniformCut/Score/Basic.lean) uses the score theorem for its list-based objective. [NonuniformCut](../SparsestCut/Nonuniform/Score/Graph.lean) uses the capacity theorem for a sparse ordered-pair cost. These bounds cover evaluating a supplied cut. Finding a cut requires a separate proof.

[Energy of a sum](Energy/Sum.lean) takes two length-prefixed vectors and the stored graph. It builds the sum in scratch and applies the Laplacian to it. The final dot product uses the same result routine as the matrix scalar programs. Both vectors and all three graph arrays remain available for later calls.

## Calling energy with live data

`energyAt_spec` accepts any memory containing the encoded input at address zero. Supply a fitting destination in register 11. The routine sets up the two zero registers, scans the edges and writes the result in at most 17m + 13 instructions. It leaves all other cells unchanged, so a destination outside the input preserves it for later calls. The [nonuniform cut objective](../SparsestCut/Nonuniform/Score/Graph.lean) uses this contract on both trivial and proper sides.

[`Cut.evaluate_keep`](Cut/Call.lean) uses register 11 for a destination after the membership vector. It writes the capacity, smaller side size and ratio in three consecutive cells, preserving the rest of memory. The call costs at most 17m + 6n + 30 instructions including initialization and a zero-denominator test. Empty and full sides return ratio zero. The standalone program above accepts proper sides, which have positive denominator, and uses the first three cells for output.

## Electrical flows and smoothing

The [resolvent](../AlgorithmMath/Graph/Electrical/Basic.lean) P = (I + L)⁻¹ is symmetric and row-stochastic. [The stopped walk](../AlgorithmMath/Graph/Electrical/Walk.lean) has limiting endpoint law P. [Cut escape](../AlgorithmMath/Graph/Electrical/Cut.lean) identifies outflow with the probability mass crossing the cut. [Maximum edge loads](../AlgorithmMath/Graph/Electrical/Load.lean) use the total variation distance between two rows of P. The path examples check [exact voltages and escape](../AlgorithmMath/Graph/Examples/Path.lean) and [incident loads](../AlgorithmMath/Graph/Examples/PathLoads.lean).

[The smoothing objective](../AlgorithmMath/Graph/Smoothing/Basic.lean) has unique minimizer Px. Gradient descent starting at zero converges for every bound B at least 1 + twice the maximum weighted degree, including disconnected graphs. These mathematical theorems do not require a machine representation.

The [smoothing program](Smoothing/Work.lean) reads the three edge arrays, the input vector and k. It computes degrees in one scratch vector, takes their maximum (zero on empty input), and reuses the vector for Ly. The iterate starts at zero. Each [update](Smoothing/Step.lean) overwrites y in place, leaving the graph and input unchanged. `program_error` bounds the distance to any minimizer by (1 − 1/B)ᵏ times its Euclidean norm. `linear` charges at most 15n + 22m + 49 + k(19n + 38m + 30) instructions, including the result header and halt. The checked [unit edge](../AlgorithmTests/Graph/Smoothing.lean) reaches (1/3, −1/3) in one step within 207 instructions.

## Laplacian refinement

The [projection solver](Solver/Projection.lean) is a minimal instance for idempotent Laplacians. [Refinement.Basic](../AlgorithmMath/Graph/Refinement/Basic.lean) starts at zero and adds a correction for b − Lx at each step. The [solver interface](Solver/Basic.lean) asks for a factor of two improvement in the energy seminorm only on the range of L. The [iteration input](Solver/Iteration.lean) contains the three edge arrays, a length-prefixed b and k. Consistency is a proof obligation. No solution or prepared solver data is encoded.

For preparation time P and query time Q, [Solver.refinement](Solver/Work.lean) costs at most P + 4n + 31 + k(Q + 24n + 38m + 37) instructions through halt. Its answer satisfies the relative bound 2⁻ᵏ for every solution. The word bound in `Solver.work` allows space for three vectors and the solver's own scratch. A [two-vertex check](../AlgorithmTests/Graph/Solver.lean) verifies two iterations, including a zero residual, within 325 instructions.

## Two-sided threshold sweep

[The sweep](Sweep/Scan.lean) reads the same edge triples and vertex vector as energy. Nonconstant scores guarantee a strict gap. [Tournament sort](../MatrixKernels/Order/Sort.lean) builds the permutation and inverse. The [edge pass](Sweep/Edges.lean) reuses the tree for a difference array. It adds each weight at the earlier rank and subtracts it at the later rank. [Inclusive prefix sums](Sweep/Prefix.lean) then give every prefix capacity.

[Selection](Sweep/Select.lean) considers only strict gaps. The [smaller side](Sweep/Side.lean) minimizes expansion among both signs of the [squared median thresholds](../AlgorithmMath/Graph/Sweep/Median.lean). The median and thresholds serve as mathematical witnesses. The machine needs only ranks, capacities and key comparisons.

| Entry point | Instructions | Result |
| --- | --- | --- |
| `scan_spec` with both rank arrays supplied | ≤ 48n + 41m + 52 before halt | Membership vector |
| [`work`](Sweep/Work.lean) from scores | ≤ 107n + 41m + 19n⌊log₂ n⌋ + 61 through halt | Membership vector |
| [`scored_work`](Sweep/Work.lean) from scores | ≤ 120n + 58m + 19n⌊log₂ n⌋ + 98 through halt | Membership, capacity, balance and expansion |

[Scoring](Sweep/Score.lean) pays to copy the winning indicator over the input scores, then calls the cut evaluator. On the [four-vertex path](../AlgorithmTests/Graph/Sweep.lean), sorting and sweeping take at most 764 instructions, or 904 with scoring. [UniformCut](../SparsestCut/Uniform/Sweep/Work.lean) derives a factor-two improvement for a qualifying low-energy iterate of a valid walk.

## Sparse refinement

[Supplied factors](Refinement/SparseCost.lean) and [degree preconditioning](Refinement/LocalSolve.lean) support logarithmic word widths. Each of the 4p iterations directly applies the [shifted Laplacian](Edges/Shift.lean) and costs at most 58n + 38m + 34q + 77 for q edits. [UniformCut](../SparsestCut/Uniform/Solver/Sparse.lean) derives the relative energy guarantee and uniform search theorems. The [solver guide](../SPARSE_SOLVER.md) gives the full budgets through halt.

## Exact electrical responses

[`Electrical.dense_bound`](Electrical/Work.lean) takes the graph and a side. It returns $P1_S$, signed edge currents and the escape mass. [The output proof](Electrical/Result.lean) identifies the scalar with the limit of the stopped walk. Preparing the inverse costs at most $48n^3+27n^2+33n+62m+59$. A response costs $14n^2+14n+17m+56$ after setup. One complete request costs at most $48n^3+41n^2+47n+79m+116$ through halt. A different [shifted solver](Electrical/ShiftedSolver.lean) can reuse the proof if it satisfies the exact solve and storage contract.

On the four-vertex unit path with starts at the first two vertices, [the program](../AlgorithmTests/Graph/Electrical.lean) returns voltages $(6,5,2,1)/7$, currents $(1,3,1)/7$ and escape mass $3/7$ within 4,269 instructions. [The load example](../AlgorithmMath/Graph/Examples/PathLoads.lean) computes maximum loads $8/21$ and $9/21$ on the edges at the second vertex. [A single edge](../AlgorithmMath/Graph/Examples/Overlap.lean) of rate $1/3$ illustrates the overlap of the two spectral cases.

Two clients reuse the inverse.

* [Power iteration](Electrical/Power/Work.lean) centers the supplied vector. It stops at the first nonzero iterate whose Laplacian energy is at most its squared norm, or after k solves. It returns the iterate, a flag and the number u of solves. The bound is $48n^3+27n^2+47n+62m+106+u(14n^2+29n+71)$ including halt.
* [The probe program](Electrical/Probe/Work.lean) applies P to q supplied probes with a rectangular product. It returns an m by q table of absolute currents divided by twice the supplied capacities, using guarded division. The work through halt is $O(n^3+m+qn^2+mq+1)$. [Row medians](../MatrixKernels/Order/MedianWork.lean) can reduce this table.

## Sparsification and elimination

[Exact compression](Coalesce/Work.lean) combines the two orientations of every unordered vertex pair and drops loops and zero totals. With z output edges, the result preserves every quadratic form and satisfies $z\le\min(m,n(n-1)/2)$. It costs at most $52+20n^2+17m+14z$ including halt. The algorithm uses quadratic space. The edge bound can be attained on a complete graph.

[Schur elimination](Schur/Machine/Work.lean) builds a reusable factor from the three edge arrays and a diagonal. [The cut library](../SparsestCut/Uniform/Solver/Exact.lean) specializes it to positive shifts and to unshifted, possibly disconnected Laplacians with consistent demand.

The [discrete solver](Sampled/Discrete/Public.lean) generates uniform random words or fair bits, verifies factor construction and refinement, and counts queries, time and peak storage. See the [framework guide](../docs/DISCRETE_RANDOMNESS.md).

For singular systems with supplied tickets, [the connected solver](Sampled/Radix/Connected.lean) accepts zero-sum demand. [The general solver](Sampled/Radix/Solve.lean) handles consistent demand even on disconnected graphs. [The factor theorem](Sampled/Radix/Paper.lean) gives tunable spectral accuracy and cubic-logarithmic expected size and work. The [verification inventory](../docs/KYNG_SACHDEVA.md) describes the lossless radix ticket encoding and the [single-field alternative](Sampled/Laplacian/Solve.lean).

[The randomized builder](Sampled/Builder.lean) processes a uniform pivot from a pool, reads the live row, draws a clique batch and appends the new edges. The [path proof](Sampled/Cost.lean) pays for stale entries, sampling and producing the packed factor. [The law](../AlgorithmMath/Graph/Incidence/Law.lean) and [the execution bound](Sampled/Measured.lean) use supplied exact-real tickets. [The checked solver](Sampled/Solve/Work.lean) constructs the factor, iterates and tests the residual on one store. See [the solver guide](../SPARSE_SOLVER.md) for the ticket law, simultaneous spectral event, logarithmic split schedule, second moments and step bounds.

## Verification

```sh
lake build GraphAlgorithms
lake env lean --run Replay.lean GraphAlgorithms
```
