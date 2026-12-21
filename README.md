# Verified matrix and graph algorithms

Lean proofs of correctness and running time for linear algebra, graph algorithms, sparsest cut and matrix discrepancy. Programs run on [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/552d1a36b4bb772c8cdf26274efcee06ea9d190d). The [manifest](lake-manifest.json) pins the dependencies for Lean 4.37.0.

## Start with an ordinary function

For a weighted graph G and vector x, the quadratic form $x^\top L_G x$ is the sum of the weighted squared differences across the edges. The mathematical definition uses a matrix. The program scans the edge list and looks up two vector entries per edge.

```lean
import GraphAlgorithms
open GraphAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO (fun a : EnergyInput => a.graph.energy a.x)
    (fun m => m + 1) EnergyInput.m :=
  energy_work

example : RealComputableInO (fun a : Cut.Instance =>
    Cut.capacity a.graph a.side) (fun m => m + 1) Cut.Instance.m :=
  Cut.capacity_work
```

[The proof](GraphAlgorithms/Energy.lean) gives **17m + 12 instructions** for m stored edges, including the output write and halt. A cut uses a supplied membership vector. Starting from a vertex list instead requires [building that vector](UniformCut/ListScore.lean). Counting the smaller side and dividing to compute expansion gives [a different bound](GraphAlgorithms/CutScore.lean) of 17m + 6n + 25 for a proper cut on n vertices.

For a vector reduction, [compile the scalar formula](MatrixAlgorithms/README.md#compile-a-scalar-expression). For a solver that takes an accuracy request, see [box-constrained quadratic optimization](MatrixAlgorithms/README.md#box-constrained-quadratic-optimization). The [progress ledger](PROGRESS.md) records ongoing work.

To verify a new algorithm, follow [RAMLib’s worked example](RAMLib/README.md#verify-a-new-function). It goes from negation of a real to a complete function theorem in four instructions. [Flow energy](GraphAlgorithms/FlowEnergy.lean) uses a compiled scalar computation in a verified loop. [Preconditioned iteration](MatrixAlgorithms/PreconditionedWork.lean) composes whole operators and proves a bound on the actual trajectory.

## Add an algorithm

The [compiling tutorial](MatrixAlgorithms/Tutorial.lean) derives the cost of a weighted error and proves the formula and execution bound for k corrections of the form x ↦ x + B(b − Ax). It uses just the two operator prices, a width condition and the mathematical expression. Start with the narrowest import for the task.

| Import | What it supplies |
| --- | --- |
| `RAMLib.Algebraic.Routine` | Compose calls, account for conversions and export a uniform algorithm |
| `RAMLib.GenericRAM.Recursion` | Run a decreasing tail recursion with a cost on the actual trajectory |
| `MatrixAlgorithms.PairReduction` | Compile a binary expression to a vector pass |
| `MatrixAlgorithms.StoredPair` | Keep two inputs live, reuse one in place and link reductions |
| `MatrixAlgorithms.PlanSolver` | Compose, sum, scale and shift operators and use them in a solver |
| `MatrixAlgorithms.NormalWork` | Solve with AᵀDA + μI using one sparse coordinate table |
| `GraphAlgorithms.ShiftedLap` | Reuse that construction with implicit graph incidence |
| `MatrixAlgorithms.BatchSolve` | Prepare a dense inverse once and solve a runtime-sized batch |
| `MatrixAlgorithms.ProjectedWork` | Specify an objective tolerance and obtain feasibility, accuracy and time |
| `MatrixAlgorithms.FreivaldsSupply` | Use the actual generated bits, with both halts and a shared word port |
| `UniformCut.LocalSearch` | Run in-place sparsest-cut passes to a one-vertex local minimum |

## Libraries

| Import | What to use it for |
| --- | --- |
| [RAMLib](RAMLib/README.md) | Implementation contracts, loop invariants, memory, word widths, rational specialization, random tapes and Frontier complexity |
| [MatrixAlgorithms](MatrixAlgorithms/README.md) | Vectors, coordinate and dense matrices, sorting, elimination, reusable operators, factors, Richardson iteration and Freivalds verification |
| [GraphAlgorithms](GraphAlgorithms/README.md) | Incidence, Laplacians, cuts, smoothing, electrical flows, sweeps, sparsification and exact or randomized factor construction |
| [BitComplexity](BitComplexity/README.md) | Fraction growth, a signed integer dot product and simulation of rational programs on CSLib multitape machines |
| [UniformCut](UniformCut/README.md) | Uniform sparsest cut by pricing random walks, verified scoring and sweep programs, and [sparse linear solvers](SPARSE_SOLVER.md) |
| [NonuniformCut](NonuniformCut/README.md) | SDP gap, free cuts, rational rounding and finite sign sampling |
| [Discrepancy](Discrepancy/README.md) | Low-rank signing, rational trajectories, weighted projections, Gaussian-rational arithmetic and search |

RAMLib has no application dependencies. MatrixAlgorithms builds on RAMLib. GraphAlgorithms uses both. UniformCut adds graph applications, and NonuniformCut also uses the uniform sweep mathematics. BitComplexity and Discrepancy use the matrix and RAM layers independently. Each library root imports its regression proofs.

## Reading a bound

* **Machine.** Exact-real programs use [`GenericRAM.Algebraic.real`](https://github.com/cslib-community/cslib-frontier/tree/552d1a36b4bb772c8cdf26274efcee06ea9d190d/CslibFrontier/Computability/GenericRAM/Algebraic). One memory holds tagged words and field elements. Registers are finite. Out-of-range words, invalid tags and division by zero can cause faults. [Guarded division](RAMLib/Algebraic/Arithmetic.lean) implements the total field convention. Rational results use the ordered rational instance. Field instructions have unit cost.
* **Execution.** A [block contract](RAMLib/GenericRAM/Realization.lean) proves the result, budget and preservation on the same run. A [uniform function or search theorem](RAMLib/Algebraic/Function.lean) supplies a fixed assembled program, a nonempty width domain and an encoded answer across all allowed fitting widths. Standalone bounds include halt. Calls use the live registers and memory in their preconditions.
* **Representation.** Every bound starts from its stated input. Input cells and scratch must fit even when a program only visits a small prefix. A view requires the same encoding. Intermediate copies, initialization, control flow, layout changes and output writes are charged where they occur.
* **Randomness.** A [fair-bit WordRAM program](RAMLib/Tape.lean) can supply Boolean tapes. Algebraic programs pay for reading the tape. The [sampled solver](UniformCut/NearLinearTrial.lean) instead uses supplied exact-real tickets under a proved finite law. Expected time and high-probability limits include unsuccessful executions. A probability bound on running late does not enforce a timeout.

## Research guarantees and assumptions

[Local improvement](UniformCut/LocalSearch.lean) executes a complete, repeatable uniform sparsest-cut iteration on an edge list and an initial cut. It passes the membership array and score directly between calls. It guarantees local optimality and monotonicity. The separate random-walk approximation results below have additional hypotheses.

[Uniform cut](UniformCut/Reference.lean) proves the reference approximation and failure guarantee on edge lists. [The fast reduction](UniformCut/MeasuredWork.lean) assumes routing, setup and solve bounds. It records executions for pricing, branch computations and a separate dense solve route on supplied frames. It leaves the general planner, adaptive trial integration and continuous randomness outside those machine budgets.

[Nonuniform cut](NonuniformCut/ReductionRAM.lean) checks components before rounding. If no free cut exists it requires a certified rational solver point. [The batch program](NonuniformCut/BatchWork.lean) starts with the raw Gram matrix, entry bound, capacities, demands, trial count and bits. The SDP optimizer and cross-machine tape transfer are outside this bound.

[The signing theorem](Discrepancy.lean) applies to Hermitian input. [The rational algorithm](Discrepancy/RoundWork.lean) combines the signing proof with verified selection, movement, freezing and halving calls on their respective operands. Generating the trajectory data, evaluating the potentials and reconstructing signs would require additional implementation work for a single program starting from raw matrices.

## Build and audit

Use the [pinned toolchain](lean-toolchain) or enter the optional [Nix shell](shell.nix) with `nix-shell`. On a fresh checkout, `lake exe cache get` can fetch Mathlib's cache. From the repository root run

```sh
lake build &&
lake env lean Audit.lean || exit 1
for lib in RAMLib MatrixAlgorithms GraphAlgorithms BitComplexity Discrepancy UniformCut NonuniformCut
do
  lake env lean --run Replay.lean "$lib" || exit 1
done
```

[Audit.lean](Audit.lean) checks source coverage, dependency boundaries and transitive axioms, including private declarations. It allows only `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) rechecks each library and its local dependencies in a fresh kernel environment containing the external imports.

Each library has a separate test root, for instance `MatrixAlgorithms.Tests`. Lake builds both roots. The audit and replay include the regression declarations. Import the test root to access examples previously imported through the library root. Run `lake env python3 scripts/check-tutorials.py` to check the guide snippets independently. The [upstream preparation notes](UPSTREAM.md) describe how to generate and check the portable Frontier contributions.

See the [comparison with 49da1e9](COMPARISON.md) for changes to costs, assumptions and implementations, and the [module ledger](MIGRATION.md) for the disposition of each baseline file.
