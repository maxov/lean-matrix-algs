# Graph primitives

`import Algorithms.Graph` provides the weighted graph definitions and verified programs on CSLib Frontier's exact-real RAM. The graph has n vertices and m stored edges. Each edge has two endpoints and a nonnegative real weight. Parallel edges count separately, loops contribute zero to energy, and the vertex vector includes isolated vertices.

[Graph.NoParallelEdges](Basic/Theory/Parallel.lean) requires distinct unordered endpoint pairs. With loop-freeness, `NoParallelEdges.edge_count_le` gives the sharp bound of $\binom{n}{2}$ edges.

See the [topic index](../../docs/TOPICS.md#graph-algorithms) for focused imports. [Core.Basic](Basic/Theory.lean), [Cut.Basic](Cut/Theory.lean) and [Energy.Basic](Energy/Theory.lean) contain the mathematical definitions. The [edge scan](Energy/Scan.lean) feeds the [energy and capacity API](Energy/Work.lean).

| Mathematical function | Theorem | Instructions including halt |
| --- | --- | --- |
| ∑ Rᵢ fᵢ² | [`flowEnergy_work`](Energy/Flow.lean) | ≤ 10m + 11 |
| Oriented incidence Bx | [`Edges.incidence_work`](Incidence/Incidence.lean) | ≤ 14m + 22 |
| Transposed incidence Bᵀy | [`Edges.transpose_work`](Incidence/Transpose.lean) | ≤ 4n + 23m + 29 |
| Normalize capacities and return the unit | [`Edges.normalize_work`](Incidence/Unit.lean) | ≤ 21m + 28 |
| Normalize and compact edges with original indices | [`Edges.reduceGraph_work`](Incidence/Compress.lean) | ≤ 65m + 75 |
| Normalize, compact and compute the sampling parameter b | [`Edges.prepareGraph_work`](Incidence/Budget.lean) | ≤ 71m + 4b + 99 |
| Weighted degree | [`Edges.degree_work`](Incidence/Degree.lean) | ≤ 4n + 22m + 26 |
| Laplacian Lx | [`Edges.lap_work`](Incidence/Laplacian.lean) | ≤ 4n + 38m + 29 |
| (x + y)ᵀL(x + y) | [`EnergySum.work`](Energy/Sum.lean) | ≤ 23n + 38m + 49 |
| xᵀLx | [`energy_work`](Energy/Work.lean) | ≤ 17m + 12 |
| Boundary capacity of a cut | [`Cut.capacity_work`](Energy/Work.lean) | ≤ 17m + 12 |
| Capacity, smaller side size and expansion | [`Cut.score_work`](Cut/Score.lean) | ≤ 17m + 6n + 25 |

[Flow energy](Energy/Flow.lean) uses the 24-register vector layout with two length-prefixed lists. The first contains resistances and the second contains signed flows. The [reduction](../Matrix/Vector/Dot.lean) reads each pair once. It accepts zero resistances and needs no graph endpoints. Only the final scalar store changes memory.

The graph energy and cut programs share the 24-register file and tagged memory of the matrix kernels. The input occupies 3m + n + 2 cells in order, starting at address zero. It contains m, the triples (source, destination, weight), n and the n vector values. The entire encoding must fit. For a cut, the vector is the supplied zero-one membership indicator. The [list-input program](../../Applications/Cut/Uniform/Score/List.lean) also pays for constructing the indicator.

## Source map

| Task | Where to look |
|---|---|
| Define a graph | [Basic](Basic/) fixes the orientation and edge weights. [Examples](Examples/) includes exact voltages on paths. |
| Apply the Laplacian | [Incidence](Incidence/) applies sparse operators. [LapMatrix](LapMatrix/) assembles a flat matrix. |
| Score or select a cut | [Energy](Energy/) contains quadratic forms. [Cut](Cut/) adds capacity and scoring. [Sweep](Sweep/) selects a threshold. |
| Compute electrical responses | [Electrical](Electrical/) covers the resolvent, power iteration and probe tables. |
| Find a connectivity threshold | [Connectivity](Connectivity/) groups oriented edges and computes [strict components](Connectivity/Theory/Threshold.lean). [Network.bottleneck_spec](Connectivity/Theory/Bottleneck.lean) certifies a threshold and a witnessing cut, including ties. [Network.bottleneckCode_spec](Connectivity/Bottleneck.lean) computes both from stored edges using two union-find scans. |
| Apply the same congestion approximator repeatedly | [Queries](Queries/) saves the graph and vectors, converts the sampled hierarchy once and returns mixed forward and transpose products. Start with [Queries.verified](Queries/Run.lean) and the [adjoint example](../../Examples/Queries.lean). |
| Construct a congestion approximator | [Congestion](Congestion/) defines the all-demand guarantee. [Network.verified_approximator](FairFlow/VerifiedApproximator.lean) runs from the original graph arrays through halt, including fair flows and shipment extraction. The [hierarchy builder](FairFlow/Parameters/Builder.lean) accepts dimensions and the measured capacity scale at runtime. The [proof map](../../docs/CONGESTION.md) covers the randomized hierarchy, corrected trimming and uniform cut application. |
| Approximate maximum flow | [MaxFlow](MaxFlow/) constructs the hierarchy and returns a full flow and a certifying cut. [Compare the costs](../../docs/CONGESTION.md#approximate-maximum-flow) of the [accelerated solver](MaxFlow/Accelerated/Complexity.lean) and the [fair-flow program](MaxFlow/Fixed/Complexity.lean). |
| Estimate effective resistances | [Tolerances.peak](../Laplacian/Resistance/Peak.lean) prepares one reusable table for all pairs on connected support. |
| Sparsify a weighted graph | [General.automatic](../Laplacian/Sparsification/Automatic.lean) takes the original edge arrays and real tolerances, including disconnected inputs. |
| Compute fair cuts and flows | [FairFlow](FairFlow/) includes [Input.scheduled](FairFlow/Construction.lean) for the sampled hierarchy with computed answers, sparse RAM calls, [signed extraction](Congestion/EngineRaw.lean) and a separate price for local preparation. |
| Maintain paths in a changing forest | [DynamicForest](DynamicForest/) implements path queries and updates for signed flow extraction. |
| Solve a system | Continue to the [Laplacian chapter](../Laplacian/README.md) for elimination, concentration, factorization and refinement. |

[Mathematics](Theory.lean) · [Public root](../Graph.lean) · [Tests](../../Tests/Graph/) · [Project index](../../docs/TOPICS.md)

## Stored graph operators

[The 24-register operators](Incidence/Layout.lean) read three length-prefixed arrays of source indices, target indices and weights. They use the supplied edge order. The [application layout](../Matrix/Operator/Application.lean) puts the output dimension first, followed by the length-prefixed operand and the graph block prefixed by its cell count. It writes a length-prefixed answer after the input and needs space for the one-past pointer. The word bound includes the full layout, even when the work for Bx depends only on the number of edges. Degree computation uses the three arrays followed by n and reuses n as the output header. It reads the weight array twice.

[Edges.Laplacian](Incidence/Laplacian.lean) clears one output vector and accumulates the two endpoint contributions. A self-loop adds its weight twice to the degree. Its two signed contributions cancel for the transposed incidence, and its flux is zero for the Laplacian. `Edges.simple_spec` specializes the Laplacian to a Mathlib simple graph when the adjacency matrices agree. [Assembled checks](../../Tests/Graph/Edges.lean) verify parallel edges, an isolated vertex, a loop and an edgeless graph.

## Reusing an implementation

[The graph identity](Basic/Theory.lean) rewrites xᵀLx as a sum over edges. [The cut identity](Cut/Theory.lean) specializes the same expression to capacity. The [view rule](../../Computation/Algebraic/Function.lean) then reuses the energy bound without changing the machine input or output.

```lean
import Algorithms.Graph.Energy.Work
open GraphAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO (fun a : Cut.Instance => a.graph.energy (Cut.indicator a.side))
    (· + 1) Cut.Instance.m := by
  simp_rw [Cut.energy_eq_capacity]
  exact Cut.capacity_work
```

For a full score, [a second scan](Cut/Balance.lean) counts the selected vertices. [The final block](Cut/Score.lean) compares that count with its complement and proves the smaller size positive before dividing. `Cut.Instance.valid` excludes empty and full sides. `Cut.score_spec` permits writes only at addresses 0, 1 and 2, which receive capacity, balance encoded as a real and expansion. `Cut.score_run` includes assembly and halt. [The checks](../../Tests/Graph/Edges.lean) cover both comparison paths, parallel edges, a self-loop, an edgeless graph and rejection of improper cuts.

[Applications.Cut.Uniform](../../Applications/Cut/Uniform/Score/Theory/Basic.lean) uses the score theorem for its list-based objective. [Applications.Cut.Nonuniform](../../Applications/Cut/Nonuniform/Score/Graph.lean) uses the capacity theorem for a sparse ordered-pair cost. These bounds cover evaluating a supplied cut. Finding a cut requires a separate proof.

[Energy of a sum](Energy/Sum.lean) takes two length-prefixed vectors and the stored graph. It builds the sum in scratch and applies the Laplacian to it. The final dot product uses the same result routine as the matrix scalar programs. Both vectors and all three graph arrays remain available for later calls.

## Calling energy with live data

`energyAt_spec` accepts any memory containing the encoded input at address zero. Supply a fitting destination in register 11. The routine sets up the two zero registers, scans the edges and writes the result in at most 17m + 13 instructions. It leaves all other cells unchanged, so a destination outside the input preserves it for later calls. The [nonuniform cut objective](../../Applications/Cut/Nonuniform/Score/Graph.lean) uses this contract on both trivial and proper sides.

[`Cut.evaluate_keep`](Cut/Call.lean) uses register 11 for a destination after the membership vector. It writes the capacity, smaller side size and ratio in three consecutive cells, preserving the rest of memory. The call costs at most 17m + 6n + 30 instructions including initialization and a zero-denominator test. Empty and full sides return ratio zero. The standalone program above accepts proper sides, which have positive denominator, and uses the first three cells for output.

## Electrical flows

The [resolvent](Electrical/Theory.lean) P = (I + L)⁻¹ is symmetric and row-stochastic. [The stopped walk](Electrical/Theory/Walk.lean) has limiting endpoint law P. [Cut escape](Electrical/Theory/Cut.lean) identifies outflow with the probability mass crossing the cut. [Maximum edge loads](Electrical/Theory/Load.lean) use the total variation distance between two rows of P. The path examples check [exact voltages and escape](Examples/Theory/Path.lean) and [incident loads](Examples/Theory/PathLoads.lean).

For shifted inversion via gradient descent, see [smoothing](../Laplacian/README.md#smoothing-and-shifted-systems).

## Two-sided threshold sweep

[The sweep](Sweep/Scan.lean) reads the same edge triples and vertex vector as energy. Nonconstant scores guarantee a strict gap. [Tournament sort](../Matrix/Order/Sort.lean) builds the permutation and inverse. The [edge pass](Sweep/Edges.lean) reuses the tree for a difference array. It adds each weight at the earlier rank and subtracts it at the later rank. [Inclusive prefix sums](Sweep/Prefix.lean) then give every prefix capacity.

[Selection](Sweep/Select.lean) considers only strict gaps. The [smaller side](Sweep/Side.lean) minimizes expansion among both signs of the [squared median thresholds](Sweep/Theory/Median.lean). The median and thresholds serve as mathematical witnesses. The machine needs only ranks, capacities and key comparisons.

| Entry point | Instructions | Result |
| --- | --- | --- |
| `scan_spec` with both rank arrays supplied | ≤ 48n + 41m + 52 before halt | Membership vector |
| [`work`](Sweep/Work.lean) from scores | ≤ 107n + 41m + 19n⌊log₂ n⌋ + 61 through halt | Membership vector |
| [`scored_work`](Sweep/Work.lean) from scores | ≤ 120n + 58m + 19n⌊log₂ n⌋ + 98 through halt | Membership, capacity, balance and expansion |

[Scoring](Sweep/Score.lean) pays to copy the winning indicator over the input scores, then calls the cut evaluator. On the [four-vertex path](../../Tests/Graph/Sweep.lean), sorting and sweeping take at most 764 instructions, or 904 with scoring. [Applications.Cut.Uniform](../../Applications/Cut/Uniform/Sweep/Work.lean) derives a factor-two improvement for a qualifying low-energy iterate of a valid walk.

## Exact electrical responses

[`Electrical.dense_bound`](Electrical/Work.lean) takes the graph and a side. It returns $P1_S$, signed edge currents and the escape mass. [The output proof](Electrical/Result.lean) identifies the scalar with the limit of the stopped walk. Preparing the inverse costs at most $48n^3+27n^2+33n+62m+59$. A response costs $14n^2+14n+17m+56$ after setup. One complete request costs at most $48n^3+41n^2+47n+79m+116$ through halt. A different [shifted solver](Electrical/ShiftedSolver.lean) can reuse the proof if it satisfies the exact solve and storage contract.

On the four-vertex unit path with starts at the first two vertices, [the program](../../Tests/Graph/Electrical.lean) returns voltages $(6,5,2,1)/7$, currents $(1,3,1)/7$ and escape mass $3/7$ within 4,269 instructions. [The load example](Examples/Theory/PathLoads.lean) computes maximum loads $8/21$ and $9/21$ on the edges at the second vertex. [A single edge](Examples/Theory/Overlap.lean) of rate $1/3$ illustrates the overlap of the two spectral cases.

Two clients reuse the inverse.

* [Power iteration](Electrical/Power/Work.lean) centers the supplied vector. It stops at the first nonzero iterate whose Laplacian energy is at most its squared norm, or after k solves. It returns the iterate, a flag and the number u of solves. The bound is $48n^3+27n^2+47n+62m+106+u(14n^2+29n+71)$ including halt.
* [The probe program](Electrical/Probe/Work.lean) applies P to q supplied probes with a rectangular product. It returns an m by q table of absolute currents divided by twice the supplied capacities, using guarded division. The work through halt is $O(n^3+m+qn^2+mq+1)$. [Row medians](../Matrix/Order/MedianWork.lean) can reduce this table.

## Verification

```sh
lake build Graph
lake env lean --run Replay.lean Graph
```
