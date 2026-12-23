# Dependency and interface map

[Generated subject graph](IMPORTS.md) · [Theory imports](THEORY.md) · [Topic index](TOPICS.md)

The [audit](../Audit.lean) checks subject dependencies, internal interfaces,
coverage and axioms. The [import checker](../scripts/import_graph.py)
examines compiled module imports before grouping them by subject. Both
include private imports.

| Producer | What a consumer can use |
|---|---|
| [Foundations](../Foundations/README.md) | Pure mathematics without a machine model |
| [Computation](../Computation/README.md) | Generic verification rules for existing Frontier executions |
| [Algorithms](../Algorithms/README.md) | Verified data structures, priced operators, graph contracts and solver results |
| [Applications](../Applications/README.md) | Reductions, end-to-end pricing and failure budgets |

Within Computation, the basic RAM, program, field and memory modules
support Record, Storage, Random, Bits and Parameters. Storage can also
use Record. Parameters can use Record, Storage and Random. Bits and Random
remain independent. Journal uses record operations to log overwritten
cells. Stable selection on records belongs to [Streams](../Algorithms/Streams/).
Matrix owns pages and offsets. Graph decides which objects stay live there.

The cut applications share [Common](../Algorithms/Cut/Common/) and cannot
import one another. Tests and examples consume production libraries.
Keep the reverse direction closed.

## From definitions to programs

* **Independent mathematics.** [Core.Types](../Algorithms/Matrix/Core/Theory/Types.lean) defines
  `Vec n = Fin n → ℝ` and length-indexed pairs. The [pure entry points](TOPICS.md#mathematics)
  include elimination, convergence, graph cuts and signing. The mathematical
  recursion in `Foundations.Recursion.TailRec` and probability lemmas in `Foundations.Probability.Rejection`
  are independent of machine semantics. In particular, `Applications.Cut.Uniform.LocalSearch.Theory.Minimum`
  and `Algorithms.Matrix.Freivalds.Theory` use those modules without a RAM interpreter.
* **Algorithm interfaces.** `Scalar` certifies a two-input computation.
  `Routine` bundles a representation change, code, a price and an effect.
  `Family` and `Plan` specialize to stored linear maps. These interfaces
  carry implementation proofs, so importing them brings the machine model.
* **Implementations.** A typical chain goes from encoding and layout to a
  live kernel and then to an assembled program. For example,
  [COO.Layout](../Algorithms/Matrix/Sparse/Layout.lean) supplies addresses to
  [COO.MulVec](../Algorithms/Matrix/Sparse/MulVec.lean),
  [bilinear forms](../Algorithms/Matrix/Sparse/Bilinear.lean) and
  [graph degree](../Algorithms/Graph/Incidence/Degree.lean). Only the product client
  needs its particular output placement.
* **Operator composition.** [Operator.Normal](../Algorithms/Matrix/Operator/Normal.lean)
  combines plans with a common representation. The [coordinate](../Algorithms/Solvers/Richardson/NormalWork.lean)
  and [graph](../Algorithms/Laplacian/Solve/Solver/ShiftedLaplacian.lean) instances separately prove
  the action and cost. Both use `Solver.diagonal_time`. The operator API
  imports neither solver nor application.
* **Tests.** [Tests](../Tests.lean) imports regression
  proofs, [client files](../Tests/Matrix.lean) and
  [alias checks](../Tests/Matrix/Aliases.lean). The graph and
  uniform-cut `Examples` directories in `Theory` contain reusable
  named results. Their regression clients live in `Tests`.

The [audit](../Audit.lean) checks these dependencies using Lean's module
headers. Internal implementation proofs can be transitively visible,
especially in files using traditional Lean imports. Use the topic entry
points in clients. The stable contract is the named theorem and its
hypotheses. Do not rely on incidental imports, register helpers or the
names of compiler-generated equations.

## Checking a new client

The [worked examples](../Examples/README.md) use focused imports. The
[client check](../scripts/check_clients.py) looks for the promised results
in compiled proof bodies. It also rejects direct uses of Computation in
these clients beyond the listed observations of random sources and exits.
The audit checks direct uses of internal modules and Frontier machine
operations. The sparse example spells out the actual final execution.

For a new generic rule, [verify](../scripts/verify.sh) checks whether
its module has a consumer. [The Frontier check](../scripts/Frontier.lean)
detects repeated public theorem statements and definitions with identical
types and bodies among imported CSLib declarations. Look for more general
results as well. This comparison cannot identify different formulations
of the same fact.

To test independence from a concrete layout after a build, run
`python3 scripts/check-round-layout.py`. It copies the build into a temporary
directory, reverses the saved registers and rechecks five clients. Allow
free space for a second local build. The dependencies are shared.

## Choosing an interface

| Need | Start here | When to use a different route |
|---|---|---|
| Reduce two vectors | [Vector.Reduction](../Algorithms/Matrix/Vector/Reduction.lean) | Use [Vector.Pipeline](../Algorithms/Matrix/Vector/Pipeline.lean) when an intermediate vector stays live. Use [Vector.Fold](../Algorithms/Matrix/Vector/Fold.lean) for sequential dependence on an accumulator. |
| Matrix times vector | [COO.MulVec](../Algorithms/Matrix/Sparse/MulVec.lean) or [Dense.MulVec](../Algorithms/Matrix/Dense/MulVec.lean) | The dense input has length-prefixed rows. Flat [row-major tables](../Algorithms/Matrix/RowMajor/Layout.lean) store m,n and one contiguous vector. Converting between them needs a proof and possibly a copy. |
| Apply and compose linear maps | [Operator.Plans](../Algorithms/Matrix/Operator/Plans.lean) | [Operator.Family](../Algorithms/Matrix/Operator/Family.lean) has a stronger output-only write guarantee. [Operator.Application](../Algorithms/Matrix/Operator/Application.lean) uses a compact single-leaf layout. A plan allows private scratch and stack cells. |
| Solve or bound error | [Plans.Richardson](../Algorithms/Solvers/Richardson/Program.lean) | Use [Preconditioned.Diagonal](../Algorithms/Solvers/Preconditioning/Diagonal.lean) for explicit buffer reuse and leaf history. Use [Dense.Work](../Algorithms/Solvers/Richardson/Dense/Work.lean) for the specialized dense program. [Projected.Work](../Algorithms/Solvers/ProjectedGradient/Work.lean) takes an accuracy request and computes its own step count. |
| Reuse a matrix | [Elimination.BatchSolve](../Algorithms/Matrix/Elimination/BatchSolve.lean) prepares one inverse | [Operator.Shared](../Algorithms/Matrix/Operator/Shared.lean) reuses one product, [Operator.Service](../Algorithms/Matrix/Operator/Service.lean) retains stored data between calls, and [Operator.Adjoint](../Algorithms/Matrix/Operator/Adjoint.lean) changes the COO view. Input replacement and physical transposition have their own costs. |
| Graph quadratic form | [Energy.Work](../Algorithms/Graph/Energy/Work.lean) scans interleaved triples | [Edges.Layout](../Algorithms/Graph/Incidence/Layout.lean) stores three separate arrays for operator queries. [Score.List](../Applications/Cut/Uniform/Score/List.lean) pays to build membership from a vertex list. |
| Verify a matrix product | [Freivalds.Law](../Algorithms/Matrix/Freivalds/Law.lean) for supplied bits | [Freivalds.Supply](../Algorithms/Matrix/Freivalds/Supply.lean) includes the supplier on a shared word port. The [sampled graph solver](../Applications/Cut/Uniform/Solver/NearLinearTrial.lean) instead consumes exact-real tickets under a finite law. |

## Reading a guarantee

1. **Model and representation.** The exact-real RAM stores tagged words and
   field elements together. Rational programs use the ordered rational
   instance. Both charge one field operation as a unit. Invalid tags, address
   overflow or an unguarded zero divisor can fault. [Checked division](../Computation/Algebraic/Arithmetic.lean)
   implements Mathlib's total convention. Bit lengths and multitape ticks
   belong to [Algorithms.Matrix.DotProduct](../Algorithms/Matrix/DotProduct/README.md).
2. **Entry and exit.** `Exec` specifies an exact number of block steps.
   `ExecWithin` gives a witness at or below a budget. `Realizes` connects
   the result and frame to the same execution. Read its precondition for
   live state versus initialized input. `Frame` describes the exit state,
   while `WritesIn` also restricts intermediate stores. `ExecutesSlice`
   includes the final halt and a readable encoded answer.
3. **Width and uniformity.** A fixed assembled program covers all allowed
   fitting widths. `InputFits` includes cell admissibility. `UniformComputableInO`
   separates the size measure from the width predicate.
   `RealComputableInO` uses a logarithmic width tied to its size measure.
   For sparse products, n can affect width even if the program reads a
   single entry of x. For search, check the validity predicate and the
   relation on acceptable outputs.
4. **Random or conditional claims.** Distinguish an individual tape's run,
   the distribution of outputs, expected budget and high-probability tail.
   Early exit may save reads without saving bit generation. Check whether
   a bound assumes precomputed data, a solver point, a price for an oracle,
   or a contraction. See [scope by application](TOPICS.md#sparsest-cut).
