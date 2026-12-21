# Dependency and interface map

Use the [topic index](TOPICS.md) to find a specific operation. The table
lists the **direct local library dependencies** across each public tree.
A focused file can use far fewer dependencies than its library root.

| Library and guide | Main namespaces | Direct local dependencies |
|---|---|---|
| [AlgorithmMath](../AlgorithmMath/README.md) | [By subject](../AlgorithmMath/README.md#source-map) | None |
| [RAMLib](../RAMLib/README.md) | `RAMLib`, `RAMLib.Algebraic`, `RAMLib.Routine`, `RAMLib.Tape` | AlgorithmMath |
| [MatrixKernels](../MatrixKernels/README.md) | `MatrixAlgorithms` with `Vector`, `Dense`, `COO`, `Operator`, `Freivalds` | AlgorithmMath, RAMLib |
| [LinearSolvers](../LinearSolvers/README.md) | `MatrixAlgorithms` with `Solver`, `Richardson`, `Preconditioned`, `Projected` | AlgorithmMath, RAMLib, MatrixKernels |
| [GraphAlgorithms](../GraphAlgorithms/README.md) | `GraphAlgorithms` with `Graph`, `Cut`, `Sweep`, `Electrical`, `Solver`, `Elim` | AlgorithmMath, RAMLib, MatrixKernels, LinearSolvers |
| [BitComplexity](../BitComplexity/README.md) | `BitComplexity.IntegerDot`, `BitComplexity.Bit`, `BitComplexity.Wire.RAM` | AlgorithmMath, RAMLib, MatrixKernels |
| [Discrepancy](../Discrepancy/README.md) | `MatrixDiscrepancy` with `Algorithm`, `Gaussian.Exact`, `RationalProjector` | AlgorithmMath, RAMLib, MatrixKernels |
| [SparsestCut](../SparsestCut/README.md) | `UniformCut` and `SC` | AlgorithmMath, RAMLib, MatrixKernels, GraphAlgorithms |
| [AlgorithmTests](../AlgorithmTests/README.md) | Clients of the production namespaces | All eight production libraries |

The operator interface belongs to `MatrixKernels` because bilinear forms,
order statistics and verification use it independently of iteration. A
solver can import a few matrix operations without importing the kernel
root. The graph library can use solvers without depending on cut applications.

Within `AlgorithmMath`, matrix laws use foundations and graph laws use matrix
laws. Signing uses the matrix layer. Both cuts use graph theory.
[Nonuniform rounding](../AlgorithmMath/NonuniformCut/Rounding/Sweep.lean)
shares finite sums and sweep lemmas with the uniform problem. The
implementation branches [Uniform](../SparsestCut/Uniform.lean) and
[Nonuniform](../SparsestCut/Nonuniform.lean) can be imported independently.

## From definitions to programs

* **Independent mathematics.** [Core.Types](../AlgorithmMath/Matrix/Core/Types.lean) defines
  `Vec n = Fin n → ℝ` and length-indexed pairs. The [pure entry points](TOPICS.md#mathematics)
  include elimination, convergence, graph cuts and signing. The mathematical
  recursion in `AlgorithmMath.Foundations.Program.TailRec` and probability lemmas in `AlgorithmMath.Foundations.Probability.Rejection`
  are independent of machine semantics. In particular, `AlgorithmMath.UniformCut.LocalSearch.Minimum`
  and `AlgorithmMath.Matrix.Freivalds.Basic` use those modules without a RAM interpreter.
* **Algorithm interfaces.** `Scalar` certifies a two-input computation.
  `Routine` bundles a representation change, code, a price and an effect.
  `Family` and `Plan` specialize to stored linear maps. These interfaces
  carry implementation proofs, so importing them brings the machine model.
* **Implementations.** A typical chain goes from encoding and layout to a
  live kernel and then to an assembled program. For example,
  [COO.Layout](../MatrixKernels/COO/Layout.lean) supplies addresses to
  [COO.MulVec](../MatrixKernels/COO/MulVec.lean),
  [bilinear forms](../MatrixKernels/COO/Bilinear.lean) and
  [graph degree](../GraphAlgorithms/Edges/Degree.lean). Only the product client
  needs its particular output placement.
* **Applications.** [Operator.Normal](../MatrixKernels/Operator/Normal.lean)
  combines plans with a common representation. The [coordinate](../LinearSolvers/Plans/NormalWork.lean)
  and [graph](../GraphAlgorithms/Solver/ShiftedLaplacian.lean) instances separately prove
  the action and cost. Both use `Solver.diagonal_time`. The operator API
  imports neither solver nor application.
* **Tests.** [AlgorithmTests](../AlgorithmTests.lean) imports regression
  proofs, [client files](../AlgorithmTests/Matrix.lean) and
  [alias checks](../AlgorithmTests/Matrix/Aliases.lean). The graph and
  uniform-cut `Examples` directories in `AlgorithmMath` contain reusable
  named results. Their regression clients live in `AlgorithmTests`.

The [audit](../Audit.lean) checks these dependencies using Lean's module
headers. Internal implementation proofs can be transitively visible,
especially in files using traditional Lean imports. Use the topic entry
points in clients. The stable contract is the named theorem and its
hypotheses. Do not rely on incidental imports, register helpers or the
names of compiler-generated equations.

## Choosing an interface

| Need | Start here | When to use a different route |
|---|---|---|
| Reduce two vectors | [Vector.Reduction](../MatrixKernels/Vector/Reduction.lean) | Use [Vector.Pipeline](../MatrixKernels/Vector/Pipeline.lean) when an intermediate vector stays live. Use [Vector.Fold](../MatrixKernels/Vector/Fold.lean) for sequential dependence on an accumulator. |
| Matrix times vector | [COO.MulVec](../MatrixKernels/COO/MulVec.lean) or [Dense.MulVec](../MatrixKernels/Dense/MulVec.lean) | The dense input has length-prefixed rows. Flat [row-major tables](../MatrixKernels/RowMajor/Layout.lean) store m,n and one contiguous vector. Converting between them needs a proof and possibly a copy. |
| Apply and compose linear maps | [Operator.Plans](../MatrixKernels/Operator/Plans.lean) | [Operator.Family](../MatrixKernels/Operator/Family.lean) has a stronger output-only write guarantee. [Operator.Application](../MatrixKernels/Operator/Application.lean) uses a compact single-leaf layout. A plan allows private scratch and stack cells. |
| Solve or bound error | [Plans.Richardson](../LinearSolvers/Plans/Richardson.lean) | Use [Preconditioned.Diagonal](../LinearSolvers/Preconditioned/Diagonal.lean) for explicit buffer reuse and leaf history. Use [Dense.Work](../LinearSolvers/Dense/Work.lean) for the specialized dense program. [Projected.Work](../LinearSolvers/Projected/Work.lean) takes an accuracy request and computes its own step count. |
| Reuse a matrix | [Elimination.BatchSolve](../MatrixKernels/Elimination/BatchSolve.lean) prepares one inverse | [Operator.Shared](../MatrixKernels/Operator/Shared.lean) reuses one product, [Operator.Service](../MatrixKernels/Operator/Service.lean) retains stored data between calls, and [Operator.Adjoint](../MatrixKernels/Operator/Adjoint.lean) changes the COO view. Input replacement and physical transposition have their own costs. |
| Graph quadratic form | [Energy.Work](../GraphAlgorithms/Energy/Work.lean) scans interleaved triples | [Edges.Layout](../GraphAlgorithms/Edges/Layout.lean) stores three separate arrays for operator queries. [Score.List](../SparsestCut/Uniform/Score/List.lean) pays to build membership from a vertex list. |
| Verify a matrix product | [Freivalds.Law](../MatrixKernels/Freivalds/Law.lean) for supplied bits | [Freivalds.Supply](../MatrixKernels/Freivalds/Supply.lean) includes the supplier on a shared word port. The [sampled graph solver](../SparsestCut/Uniform/Solver/NearLinearTrial.lean) instead consumes exact-real tickets under a finite law. |

## Reading a guarantee

1. **Model and representation.** The exact-real RAM stores tagged words and
   field elements together. Rational programs use the ordered rational
   instance. Both charge one field operation as a unit. Invalid tags, address
   overflow or an unguarded zero divisor can fault. [Checked division](../RAMLib/Algebraic/Arithmetic.lean)
   implements Mathlib's total convention. Bit lengths and multitape ticks
   belong to [BitComplexity](../BitComplexity/README.md).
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
