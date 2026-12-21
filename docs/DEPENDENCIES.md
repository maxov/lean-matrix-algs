# Dependency and interface map

Use the [topic index](TOPICS.md) to find a specific operation. The table
lists the **direct local library dependencies** across each public tree.
A focused file can use far fewer dependencies than its library root.

| Library and guide | Main namespaces | Direct local dependencies |
|---|---|---|
| [RAMLib](../RAMLib/README.md) | `RAMLib`, `RAMLib.Algebraic`, `RAMLib.Routine`, `RAMLib.Tape` | None |
| [MatrixAlgorithms](../MatrixAlgorithms/README.md) | `MatrixAlgorithms` with `Vector`, `Dense`, `COO`, `Operator`, `Solver`, `Projected`, `Freivalds` | RAMLib |
| [GraphAlgorithms](../GraphAlgorithms/README.md) | `GraphAlgorithms` with `Graph`, `Edges`, `Cut`, `Sweep`, `Electrical`, `Solver`, `Elim` | RAMLib, MatrixAlgorithms |
| [BitComplexity](../BitComplexity/README.md) | `BitComplexity.IntegerDot`, `BitComplexity.Bit`, `BitComplexity.Wire.RAM` | RAMLib, MatrixAlgorithms |
| [Discrepancy](../Discrepancy/README.md) | `MatrixDiscrepancy` with `Algorithm`, `Gaussian.Exact`, `RationalProjector` | RAMLib, MatrixAlgorithms |
| [UniformCut](../UniformCut/README.md) | `UniformCut.RAM`, `UniformCut.Work`, `UniformCut.Game` | RAMLib, MatrixAlgorithms, GraphAlgorithms |
| [NonuniformCut](../NonuniformCut/README.md) | `SC` with `Scores`, `BatchRAM`, `Tapes` | RAMLib, MatrixAlgorithms, GraphAlgorithms, UniformCut |

The last dependency is small. [NonuniformCut.Sweep](../NonuniformCut/Sweep.lean)
uses the uniform sweep mathematics and finite sums. Neither cut library is
needed for graph capacity. None of the matrix algorithms depends on a
particular graph, bit model or research application.

## From definitions to programs

* **Independent mathematics.** [Types](../MatrixAlgorithms/Types.lean) defines
  `Vec n = Fin n → ℝ` and length-indexed pairs. The [pure entry points](TOPICS.md#mathematics)
  include elimination, convergence, graph cuts and signing. The mathematical
  recursion in `RAMLib.TailRec` and probability lemmas in `RAMLib.Rejection`
  are independent of machine semantics. In particular, `UniformCut.LocalMinimum`
  and `MatrixAlgorithms.Freivalds` use those modules without a RAM interpreter.
* **Algorithm interfaces.** `Scalar` certifies a two-input computation.
  `Routine` bundles a representation change, code, a price and an effect.
  `Family` and `Plan` specialize to stored linear maps. These interfaces
  carry implementation proofs, so importing them brings the machine model.
* **Implementations.** A typical chain goes from encoding and layout to a
  live kernel and then to an assembled program. For example,
  [COO.Layout](../MatrixAlgorithms/COO/Layout.lean) supplies addresses to
  [COO.MulVec](../MatrixAlgorithms/COO/MulVec.lean),
  [bilinear forms](../MatrixAlgorithms/SparseBilinear.lean) and
  [graph degree](../GraphAlgorithms/Degree.lean). Only the product client
  needs its particular output placement.
* **Applications.** [Operator.Normal](../MatrixAlgorithms/Operator/Normal.lean)
  combines plans with a common representation. The [coordinate](../MatrixAlgorithms/NormalWork.lean)
  and [graph](../GraphAlgorithms/ShiftedLap.lean) instances separately prove
  the action and cost. Both use `Solver.diagonal_time`. The operator API
  imports neither solver nor application.
* **Tests.** Each library has a separate `.Tests` root. It imports regression
  proofs, [checked client files](../MatrixAlgorithms/Tests.lean) and any
  compatibility imports. Normal library imports expose none of these tests.

The [audit](../Audit.lean) checks these dependencies using Lean's module
headers. Internal implementation proofs can be transitively visible,
especially in files using traditional Lean imports. Use the topic entry
points in clients. The stable contract is the named theorem and its
hypotheses. Do not rely on incidental imports, register helpers or the
names of compiler-generated equations.

## Choosing an interface

| Need | Start here | When to use a different route |
|---|---|---|
| Reduce two vectors | [Vector.Reduction](../MatrixAlgorithms/Vector/Reduction.lean) | Use [Pipeline](../MatrixAlgorithms/Pipeline.lean) when an intermediate vector stays live. Use [Fold](../MatrixAlgorithms/Fold.lean) for sequential dependence on an accumulator. |
| Matrix times vector | [COO.MulVec](../MatrixAlgorithms/COO/MulVec.lean) or [Dense.MulVec](../MatrixAlgorithms/Dense/MulVec.lean) | The dense input has length-prefixed rows. Flat [row-major tables](../MatrixAlgorithms/RowMajor.lean) store m,n and one contiguous vector. Converting between them needs a proof and possibly a copy. |
| Apply and compose linear maps | [Operator.Plans](../MatrixAlgorithms/Operator/Plans.lean) | [Operator.Family](../MatrixAlgorithms/Operator/Family.lean) has a stronger output-only write guarantee. [Application](../MatrixAlgorithms/Application.lean) uses a compact single-leaf layout. A plan allows private scratch and stack cells. |
| Solve or bound error | [Solver.Richardson](../MatrixAlgorithms/Solver/Richardson.lean) | Use [Preconditioners](../MatrixAlgorithms/Preconditioners.lean) for explicit buffer reuse and leaf history. Use [RichardsonWork](../MatrixAlgorithms/RichardsonWork.lean) for the specialized dense program. [ProjectedWork](../MatrixAlgorithms/ProjectedWork.lean) takes an accuracy request and computes its own step count. |
| Reuse a matrix | [BatchSolve](../MatrixAlgorithms/BatchSolve.lean) prepares one inverse | [Shared](../MatrixAlgorithms/Shared.lean) reuses one product, [OperatorService](../MatrixAlgorithms/OperatorService.lean) retains stored data between calls, and [Adjoint](../MatrixAlgorithms/Adjoint.lean) changes the COO view. Input replacement and physical transposition have their own costs. |
| Graph quadratic form | [Energy](../GraphAlgorithms/Energy.lean) scans interleaved triples | [Edges](../GraphAlgorithms/Edges.lean) stores three separate arrays for operator queries. [ListScore](../UniformCut/ListScore.lean) pays to build membership from a vertex list. |
| Verify a matrix product | [FreivaldsLaw](../MatrixAlgorithms/FreivaldsLaw.lean) for supplied bits | [FreivaldsSupply](../MatrixAlgorithms/FreivaldsSupply.lean) includes the supplier on a shared word port. The [sampled graph solver](../UniformCut/NearLinearTrial.lean) instead consumes exact-real tickets under a finite law. |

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
