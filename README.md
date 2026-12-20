# Verified matrix and graph algorithms

Lean proofs of correctness and running time for matrix discrepancy, graph cuts and linear solvers. The project uses [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/552d1a36b4bb772c8cdf26274efcee06ea9d190d) with Lean 4.37.0. The [manifest](lake-manifest.json) pins CSLib and Mathlib through Frontier.

## Start with an ordinary function

For a graph supplied as an edge list, the function below computes the quadratic form $x^\top L x$. A proof about its implementation can use the edge sum, even though the definition uses a matrix.

```lean
import GraphAlgorithms
open GraphAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO (fun a : EnergyInput => a.graph.energy a.x)
    (fun m => m + 1) EnergyInput.m :=
  energy_work

example : RealComputableInO (fun a : Cut.Instance =>
    Cut.capacity a.graph a.side) (fun m => m + 1) Cut.Instance.m :=
  Cut.capacity_work

example : RealComputableInO Cut.evaluateScore (· + 1) Cut.scoreSize :=
  Cut.score_work
```

[The same program](GraphAlgorithms/Energy.lean) reads each stored edge and looks up two vertex values. It takes at most **17m + 12 instructions** including the output write and halt. The input already contains the vector, or one membership value per vertex for a cut. The whole encoding must fit. The theorem includes empty lists, self-loops and parallel edges. [The nonuniform cut proof](NonuniformCut/Graph.lean) reuses the capacity result by rewriting the objective.

[The full score program](GraphAlgorithms/README.md) also counts the vertices on the selected side, finds the smaller side and divides by its size. For a proper cut its bound is **17m + 6n + 25 instructions**, including halt. [The uniform cut proof](UniformCut/Score.lean) uses it for the list-based mathematical objective.

## Verifying a new implementation

Use `import RAMLib` for the [generic verification library and migration plan](RAMLib/README.md). It composes correctness, instruction bounds and register and memory preservation directly on CSLib Frontier's `GenericRAM`. The [worked example](RAMLib/Regression.lean) negates a real, stores it and returns it in three instructions including halt.

## MatrixAlgorithms

Use `import MatrixAlgorithms` for [verified linear algebra on Frontier](MatrixAlgorithms/README.md). [Vector addition](MatrixAlgorithms/VectorCompose.lean) takes exactly 10n + 9 instructions. Computing x + 2y by two additions takes at most 20n + 12 including halt. Scaling, dot products and [guarded division](MatrixAlgorithms/Pointwise.lean) also run in O(n + 1) instructions, including the empty-vector case. A rectangular matrix-vector product takes at most m(9n + 11) + 16 instructions for m rows and n columns. [Sparse multiplication](MatrixAlgorithms/SparseWork.lean) takes at most 4m + 16z + 25 instructions for z stored coordinates, including duplicates.

[Contiguous matrices](MatrixAlgorithms/README.md#row-major-matrices) support addition, scaling, transpose, trace and matrix multiplication. [Bilinear forms](MatrixAlgorithms/Bilinear.lean) compute yᵀAx and preserve both inputs. [Dense storage](MatrixAlgorithms/DenseBilinear.lean) costs at most 9mn + 20m + 24 instructions and [coordinate storage](MatrixAlgorithms/SparseBilinear.lean) at most 13m + 16z + 33, including halt.

[Dense Richardson iteration](MatrixAlgorithms/RichardsonWork.lean) composes those kernels. It computes k iterations in at most 22 + k(9n² + 39n + 21) instructions with one temporary vector. [Preconditioned Richardson](MatrixAlgorithms/README.md#preconditioned-richardson-iteration) accepts two stored operators. With a diagonal preconditioner, dense inputs cost at most 23 + k(9n² + 42n + 34) steps and z stored coordinates cost at most 23 + k(35n + 16z + 42).

[Graph operators](GraphAlgorithms/README.md#stored-graph-operators) compute incidence products, transposed products, degrees and Laplacian products from endpoint arrays. For n vertices and m edges, Lx takes at most 4n + 38m + 29 instructions through halt. A separate [flow energy](GraphAlgorithms/FlowEnergy.lean) reduction takes at most 10m + 11.

[Graph smoothing](GraphAlgorithms/SmoothingWork.lean) derives the step size from weighted degrees. The assembled program returns the kth iterate with a geometric Euclidean error bound in at most 15n + 22m + 49 + k(19n + 38m + 30) instructions.

[Laplacian refinement](GraphAlgorithms/SolverWork.lean) uses a prepared correction program on the same graph arrays. Its uniform search bound includes preparation and all k queries. For consistent systems the relative error in the energy seminorm is at most 2⁻ᵏ.

[Freivalds verification](MatrixAlgorithms/FreivaldsLaw.lean) checks real matrix products with one-sided error at most 2⁻ᵏ on a fair tape. [Bounded sampling](RAMLib/Algebraic/SamplerLaw.lean) uses the same supplied-bit convention. The [WordRAM supplier](RAMLib/Tape.lean) has its own instruction and query bounds.

## Banked algorithms

Use `import MatrixAlgorithms.Banked` or `import GraphAlgorithms.Banked` for the corresponding applications. `import RealRAM` brings in both collections. The banked theorems keep their `RealRAM` names. The former `RealRAM.FrontierEnergy` module is now `GraphAlgorithms.Energy` in the `GraphAlgorithms` namespace.

The libraries below also use [banked arrays](MODEL.md) for in-place updates, frame guarantees and supplied exact-real tickets. [Frontier assembles](RealRAM/Flat.lean) the translated programs. [The transfer theorem](RealRAM/FlatTransfer.lean) bounds their running time by **3T + 1** when the program length and peak natural value fit the word width. See [the model boundaries](DESIGN.md) for the difference between these certificates and the standard exact-real machine.

The [algorithm interface](RealRAM/Complexity.lean) keeps the code available as `algorithm.program`. The remaining banked applications use the same measured interpreter with the explicitly indexed extension for quotient, remainder, min and max. See [model assumptions](MODEL.md#exact-measurements) for its charges.

For the [Phase 2 solver and bit-cost tutorials](PHASE_TWO.md), use `import MatrixAlgorithms` and `import RealRAM.PhaseTwo`. They cover reusable operators, Richardson iteration, finite random tapes, the bounded-word compiler and the separate bit machines.

## Phase 1 graph optimization

The [four verified algorithms and their exact tests](ROADMAP.md#phase-1) start from a weighted edge list. Import `GraphAlgorithms` for cut scoring, smoothing, the median sweep and electrical currents.

| Entry point | Result | Worst-case work |
| --- | --- | --- |
| [`Sweep.program_spec`](GraphAlgorithms/SweepScan.lean) | Best strict threshold cut on either side of a median for nonconstant scores | O(m + n log n) including sorting |
| [`Electrical.dense_bound`](GraphAlgorithms/ElectricalWork.lean) | Voltages, signed currents and escape mass via an exact shifted solve | O(n³ + m + 1) including setup |

For a short example of composing algorithms, [`Sweep.scored_spec`](GraphAlgorithms/SweepScore.lean) pays to copy the winning indicator into the evaluator's input vector and proves that both the indicator and its score survive. [`Sweep.Checks.path_scored`](GraphAlgorithms/SweepChecks.lean) verifies the whole sequence on a four-vertex path.

## Uniform sparsest cut

The [sparse solver guide](SPARSE_SOLVER.md) covers positive diagonal plus Laplacian systems. [Exact elimination](UniformCut/ExactElimination.lean) constructs a reusable factor from the edge list in O(1 + m + n³) steps. It also solves unshifted Laplacians for consistent right-hand sides. For p bits of relative energy accuracy, the standalone iterative solver takes O((n + m + 1)(p + 1)) steps when each shift dominates the weighted degree.

The [sampled solver](UniformCut/NearLinearTrial.lean) reads a weighted edge list, positive shifts and exact-real tickets. For $h=1+\mathrm{clog}_2(m+n)+\mathrm{clog}_2 k$, [Lean proves](UniformCut/NearLinearWork.lean) $O((m+n+1)h^3(h+p))$ expected steps through the residual test. With probability at least $1-2/k$ the same step bound and relative accuracy $2^{-p}$ hold for every right-hand side and precision. The [spectral proof](GraphAlgorithms/Banked/StoppedElimination.lean) controls both signs of the error simultaneously. The [paper-specific guarantees](UniformCut/PaperSolve.lean) cover individual rate and walk solves. Generating exact-real tickets and enforcing a hard timeout remain separate tasks.

Use `import UniformCut` for [uniform sparsest cut by pricing random walks](UniformCut/README.md). [The reference theorem](UniformCut/Reference.lean) bounds the probability of timeout or a poor cut on a `GraphAlgorithms.Graph`. The library also verifies RAM programs for [scoring a vertex list](UniformCut/ListScore.lean), [sorting and sweeping](UniformCut/SweepRAM.lean) and [solving a shifted Laplacian system](UniformCut/DenseSolve.lean). The [near-linear work bound](UniformCut/Complete.lean) assumes efficient routing setup and sparse solves.

## Nonuniform sparsest cut

Use `import NonuniformCut` for the [integrality-gap proof and rational rounding algorithm](NonuniformCut/README.md). `SC.graph_integrality_gap` takes two `GraphAlgorithms.Graph` edge lists, one for capacities and one for demands. [The graph interface](NonuniformCut/Graph.lean) reuses the sparse matrix and cut-energy proofs. The rounding algorithm uses the [uniform sweep](UniformCut/Sweep.lean) for its coarea argument and takes a certified rational SDP point when no zero-cost cut exists. See [the executable examples](NonuniformCut/Examples.lean).

## Low-rank matrix discrepancy

Use `import Discrepancy` for the [signing theorem and rational rounding algorithm](Discrepancy/README.md). [`MatrixDiscrepancy.signing_operatorNorm`](Discrepancy.lean) bounds the discrepancy of Hermitian matrices in terms of rank and variance. [`Input.round_correct`](Discrepancy/Column.lean) bounds the search for rational inputs. The [row selection](Discrepancy/RowSelect.lean) and [interpolation](Discrepancy/Charpoly.lean) proofs use the dense RAM programs. See the [executable examples](Discrepancy/Examples.lean).

## Build and audit

The Lake manifest pins the transitive dependencies. The Nix shell supplies the upstream Lean and Lake binaries with release hashes checked. On a fresh checkout, run

```sh
nix-shell
lake exe cache get
lake build
lake env lean --run Replay.lean RAMLib
lake env lean --run Replay.lean MatrixAlgorithms
lake env lean --run Replay.lean GraphAlgorithms
lake env lean MatrixAlgorithms/Banked/Regression.lean
lake env lean --run Replay.lean RealRAM
lake env lean Audit.lean
```

The cache step is optional if the dependencies have already been built. The default build includes `RAMLib`, `MatrixAlgorithms`, `GraphAlgorithms`, `RealRAM`, `Discrepancy`, `UniformCut` and `NonuniformCut`. [Audit.lean](Audit.lean) checks library boundaries, source coverage and transitive axiom dependencies for every local declaration. The audit exits with an error if it finds any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

The replay command accepts any of the library names. It rechecks that library and its local dependencies in a fresh kernel environment. With no argument it checks `Discrepancy`.

## A composition proof

Both calls must agree on the intermediate layout. The output relation, time and allowed write banks follow from the two contracts. The caller can inspect the resulting sequence.

```lean
import RealRAM
open RealRAM

example {X Y Z : Type} {A : Layout X} {B : Layout Y} {C : Layout Z}
    {f : X → Y} {g : Y → Z} {T : X → ℕ} {U : Y → ℕ} {W V : Region}
    (p : Algorithm A B (GraphOf f) T W) (q : Algorithm B C (GraphOf g) U V) :
    Algorithm A C (GraphOf (g ∘ f)) (fun x => T x + U (f x)) (Region.union W V) :=
  q.comp p
```

Use `Algorithm.relComp` when more than one intermediate answer is valid. Its time proof covers every allowed answer. [`Vector.squared_work`](MatrixAlgorithms/VectorCompose.lean) composes addition with a sum of squares on Frontier.

`Algorithm.iterate` requires a readable count and a step bound on all reachable states. `Algorithm.fixed` specializes it to a literal count. The corresponding existence lemmas work directly on `ComputableWithin`.

```lean
import RealRAM
open RealRAM

example {X : Type} {A : Layout X} {step : X → X} {c : ℕ}
    (h : ComputableWithin A A (GraphOf step) (fun _ => c)) (k : ℕ) :
    ComputableWithin A A (GraphOf (step^[k])) (fun _ => 2 + k * (c + 2)) :=
  h.fixed k
```

## Scope

| Module | Results |
| --- | --- |
| [Machine](RealRAM/Machine.lean) | Finite syntax, total semantics, exact costs, zero-cost preservation |
| [Rules](RealRAM/Rules.lean) | Sequencing, branches, bounded loops, early stopping, potential and recurrence bounds |
| [Frames](RealRAM/Frames.lean) and [Layouts](RealRAM/Layouts.lean) | Tagged bank preservation, inferred write regions and literal vector layouts |
| [Complexity](RealRAM/Complexity.lean) | Certified programs, relational composition, iteration, filter-based big O and a soft-O predicate |
| [Kernels](RealRAM/Kernels.lean) | Tabulation and scatter-add with memory preservation |
| [Vector](MatrixAlgorithms/Banked/Vector.lean) | Initialize, copy, coordinatewise arithmetic, inner product |
| [Elimination](MatrixAlgorithms/Elimination.lean), [Inverse](MatrixAlgorithms/Inverse.lean) and [SolveWork](MatrixAlgorithms/SolveWork.lean) | Gauss–Jordan elimination on the normal equations, checked inversion and solving in O(n³+1), including singularity detection |
| [GaussJordan](MatrixAlgorithms/GaussJordan.lean) and [Gram](MatrixAlgorithms/Gram.lean) | Executable inversion over ordered fields, agreement with the RAM solver, singularity and row independence tests |
| [Graph](GraphAlgorithms/Banked/Graph.lean) | Laplacian application for sampled solver clients |
| [Refinement](GraphAlgorithms/Refinement.lean) | Conditional approximation and runtime for consistent Laplacian systems |
| [Matrix interfaces](RealRAM/Interfaces.lean) and [graph interfaces](GraphAlgorithms/Banked/Interfaces.lean) | Two-stage contracts for linear and Laplacian solves, top eigenvectors and sparsification |
| [Vector](MatrixAlgorithms/VectorWork.lean) and [graph examples](GraphAlgorithms/SolverWork.lean) | Uniform vector and graph complexity results and a conditional solver theorem |

The machine charges separately for each arithmetic operation, address computation, memory access and control decision. Its exact reals are mathematical values. Arbitrary Lean functions cannot appear in the instruction syntax. Free projections are possible only when the selected value is already represented. The results are relative to the stated input and output layouts.

The linear-time vector and graph results include constant setup costs. Dense products also charge for initializing the output when the contracted dimension is zero. A coordinate list counts stored entries, including duplicates. Its transpose view reuses the existing storage with swapped roles. [`COO.transpose_work`](MatrixAlgorithms/Transpose.lean) materializes the transpose in fresh memory on the exact-real RAM.

**Conditional results.** A `Solver` supplies uniform preparation and query code with proofs of cost, preservation and contraction. For every solution z of Lz = b, `Solver.refinement` bounds the error by 2⁻ᵏ times the initial energy seminorm. `Solver.iterations_O` bounds the iteration cost by O(k(T_S + m + n)) for eventually nonempty instances. `Solver.runtime` includes preparation and initialization. No efficient solver, eigenvector algorithm or sparsifier is postulated.
