# Low-rank matrix discrepancy

Import [`AlgorithmMath.Discrepancy.Signing.Existence`](../AlgorithmMath/Discrepancy/Signing/Existence.lean) for the [signing theorem alone](../AlgorithmTests/Discrepancy/Signing.lean). The [topic index](../docs/TOPICS.md#matrix-discrepancy) separates existence, rounding and exact arithmetic. For Hermitian matrices $A_1,\ldots,A_n$ of size $d$ and rank at most $r\ge 1$, put $p=\max\{2,\lceil\log_2(2r)\rceil\}$. Given $z\in[-1,1]^n$, [the signing theorem](../Discrepancy.lean) gives signs $s_i\in\{-1,1\}$ satisfying

$$
\left\|\sum_i(s_i-z_i)A_i\right\|_{\rm op}
\le 32\sqrt p\,\sqrt{\left\|\sum_i A_i^2\right\|_{\rm op}} .
$$

```lean
import AlgorithmMath.Discrepancy.Signing.Existence
import Discrepancy.Algorithm.RoundWork
import AlgorithmMath.Discrepancy.Projector.ColumnScan

open MatrixDiscrepancy

#check signing_operatorNorm
#check Algorithm.Input.round_correct
#check Algorithm.Input.directions_unique

-- The second row is redundant. The scan returns its first admissible column.
#eval (RationalProjector.RowSelect.scanColumns
  (!![(1 : ℚ), 0; 2, 0]) (fun _ => 1) 0).2  -- 2 columns tested
```

## Source map

| Task | Where to look |
|---|---|
| Find an existence proof | Start at [Signing.Existence](../AlgorithmMath/Discrepancy/Signing/Existence.lean). [Signing](../AlgorithmMath/Discrepancy/Signing/) develops feasible states and faces. [Curvature](../AlgorithmMath/Discrepancy/Curvature/) supplies the descent direction. |
| Prove finite progress | [Analysis](../AlgorithmMath/Discrepancy/Analysis/) bounds perturbations and rounding errors. [Progress](../AlgorithmMath/Discrepancy/Progress/) counts steps and [Surrogate](../AlgorithmMath/Discrepancy/Surrogate/) replaces the spectral cap by rational polynomials. |
| Choose a direction | The [direction lemmas](../AlgorithmMath/Discrepancy/Direction/) prove rationality and uniqueness. [Direction](Direction/) supplies the call and run proofs. [Projector](Projector/) covers [basis selection](Projector/Basis/), [projector assembly](Projector/Matrix/) and [column selection](Projector/Columns/). |
| Implement exact arithmetic | [Gaussian](Gaussian/) covers [determinants](Gaussian/Determinant/), [inverses](Gaussian/Inverse/), characteristic [samples](Gaussian/Sampling/) and [interpolation](Gaussian/Interpolation/), [Taylor translation](Gaussian/Taylor/) and [dyadic scaling](Gaussian/Dyadic/). |
| Follow a run | [Algorithm](Algorithm/) separates [freezing](Algorithm/Freeze/), [motion](Algorithm/Motion/), [halving](Algorithm/Halving/) and [search accounting](Algorithm/Search/). Compare the [mathematical result](../AlgorithmMath/Discrepancy/Algorithm/Solve.lean) with [timed calls](Algorithm/RoundWork.lean). |

[Mathematics](../AlgorithmMath/Discrepancy.lean) · [Public root](../Discrepancy.lean) · [Tests](../AlgorithmTests/Discrepancy/) · [Project index](../docs/TOPICS.md)

## Two proofs of the bound

The [existence proof](../AlgorithmMath/Discrepancy/Signing/Existence.lean) allows arbitrary complex Hermitian matrices and real starting coordinates. A feasible state carries a positive definite margin. Minimizing the potential forces at least one coordinate to reach an endpoint, since an interior minimizer would have a direction of negative curvature. [Deleting that coordinate](../AlgorithmMath/Discrepancy/Signing/Faces.lean) preserves the remaining constraints. Induction recovers every sign.

The [rounding algorithm](../AlgorithmMath/Discrepancy/Projector/Columns/Basic.lean) takes rational starting coordinates and matrices whose real and imaginary parts are rational. It achieves the same bound, including when the variance is zero.

1. [Initialization](../AlgorithmMath/Discrepancy/Algorithm/Start.lean) clips the rank bound to the dimension, pairs each matrix with its negative and uses a dyadic approximation to the variance scale. [The exact comparison](../AlgorithmMath/Discrepancy/Gaussian/Charpoly.lean) checks signs of characteristic polynomial coefficients.
2. [The grid](../AlgorithmMath/Discrepancy/Gaussian/Interpolation/Slopes.lean) supplies supporting slopes. [Row selection](../AlgorithmMath/Discrepancy/Projector/RowSelect.lean) keeps independent constraints. [The column scan](../AlgorithmMath/Discrepancy/Projector/ColumnScan.lean) tests the columns of the [weighted projector](../AlgorithmMath/Discrepancy/Projector/Run.lean) in order and normalizes the first admissible one.
3. [The search](../AlgorithmMath/Discrepancy/Algorithm/Search.lean) tries the two rounded orientations or freezes a coordinate near an endpoint. [Rationality](../AlgorithmMath/Discrepancy/Algorithm/Trajectory.lean) persists through both operations. [Uniqueness](../AlgorithmMath/Discrepancy/Direction/Unique.lean) proves that the scan determines the chosen direction at every reachable nonterminal state.
4. [The run](../AlgorithmMath/Discrepancy/Algorithm/Solve.lean) terminates and reconstructs the signs. For $B=18+4d+16n$, there are at most $2000B^{66}$ updates, one final stopping check, at most $32\lceil\log_2 B\rceil$ halving levels per update and at most two candidates per level.

## What is timed

| Result | Scope |
| --- | --- |
| [`RowSelect.test_spec`](Gaussian/DenseRAM.lean) | Starting with packed rational rows, [`Rational.gram_time`](../MatrixKernels/Rational/Matrix.lean) forms their Gram matrix and returns the same decision as rational elimination. |
| [`RowSelect.cost_bound`](Gaussian/DenseRAM.lean) | For an $n$ by $d$ constraint matrix, the sum of the $n$ test budgets is at most `n * Dense.gramTime n d`. Packing and selection bookkeeping are excluded. |
| [`RowSelect.RAM.work`](Projector/Basis/Work.lean) | From the original matrix, [the program](Projector/Basis/Input.lean) returns the membership mask and packed independent rows in at most `28+n*(48n³+27n²+23n+20n²d+11nd+7d+59)` instructions through halt, including packing and every rank test. |
| [`RowSelect.RAM.project_work`](Projector/Matrix/Work.lean) | From weights and the original constraints to the full $d$ by $d$ projection. The budget is `projectBudget n d+1` through halt, including selection, the weighted transpose, three products and one inverse. The [formula](Projector/Matrix/Layout.lean) uses total rational division, even at zero. |
| [`RowSelect.RAM.Columns.work`](Projector/Columns/Work.lean) | From weights, constraints and energy matrix to the first admissible normalized direction, a success flag and the exact number of attempts. On success that count is the one-based column number. [`program_spec`](Projector/Columns/Program.lean) recovers the original column. [`execute`](Projector/Columns/Work.lean) includes all setup, both extra products, the early exit, normalization and halt. |
| [`Input.direction_run`](Direction/Run.lean) | For each visited nonterminal state, [`Direction.Call`](Direction/Call.lean) identifies the exact ordered Jacobian, weights and energy matrix, and proves an execution returning the two velocities in the unique branch within `11900(B+1)⁴` instructions. The input consists of these three rational arrays with dimensions. |
| [`Input.move_calls`](Algorithm/Motion/Trial.lean) | Both orientations of each chosen direction, one coordinate at a time. From k, the old coordinate and scale, and two velocities, [`Motion.execute`](Algorithm/Motion/Work.lean) computes the two new values with signed rounding. A call costs at most `96+136k+44 clog₂(B+7)`. |
| [`Input.freeze_call`](Algorithm/Freeze/Trial.lean) | Read the exponent and ordered active coordinates. [`Near.execute`](Algorithm/Freeze/Work.lean) uses at most `22+4k+13i` instructions for i inspected values. Equality with the threshold continues the scan. A zero sign denotes no freeze. |
| [`Gaussian.Exact.interpolate_spec`](Gaussian/DenseRAM.lean) | With the Vandermonde matrix and one component of the samples in memory, [`Rational.solve_time`](../MatrixKernels/Rational/Matrix.lean) gives the corresponding coefficients in exactly `solveTime (n+1)+10` instructions for a degree-$n$ polynomial. [`coefficients_spec`](Gaussian/DenseRAM.lean) returns both coefficient vectors in `pairTime (n+1)+1` instructions, sharing the inverse. Both bounds assume the grid and samples are supplied. |
| [`Gaussian.Exact.RAM.determinant_work`](Gaussian/Determinant/Work.lean) | The input is the dimension and the two length-prefixed rational arrays. [`execute`](Gaussian/Determinant/Work.lean) returns the exact real and imaginary determinant components within `16n³+35n+17` instructions through halt. The [callable block](Gaussian/Determinant/Loop.lean) needs two pairs of square arrays, including its input. |
| [`Gaussian.Exact.RAM.Double.inverse_work`](Gaussian/Inverse/Work.lean) | On the same input, the program writes both components of the total inverse in place. The `384n³+204n²+46n+46` bound includes materializing the [doubled matrix](../AlgorithmMath/Discrepancy/Gaussian/Inverse/Blocks.lean), inverting it once, extracting the left column of blocks and halting. |
| [`Gaussian.samples_ops`](../AlgorithmMath/Discrepancy/Gaussian/Charpoly.lean) | An arithmetic count for the pivoted determinant calls used to generate the samples. |
| [`Gaussian.Exact.RAM.Sampling.samples_work`](Gaussian/Sampling/Work.lean) | From the original matrix to both components of every sample in at most `(n+1)(16n³+21n²+35n+25)+26` instructions through halt. Each call constructs its own shift and reuses the previous workspace. |
| [`Gaussian.Exact.RAM.Interpolation.coefficients_work`](Gaussian/Interpolation/Work.lean) | The complete characteristic polynomial from raw matrix components in at most `16n⁴+85n³+257n²+372n+300` instructions. The program generates every sample, constructs the Vandermonde matrix, copies both vectors, solves once for both components and halts. |
| [`Gaussian.Exact.RAM.Translate.query_spec`](Gaussian/Taylor/Loop.lean) | After [`build_spec`](Gaussian/Taylor/Call.lean) computes and locates the original coefficients, each exact `scaleTest A q` costs at most `17n²+49n+37` instructions as a callable block. The [translation identity](../AlgorithmMath/Discrepancy/Gaussian/Taylor/Shift.lean) holds even for non-Hermitian inputs. |
| [`Gaussian.Exact.RAM.Translate.decides`](Gaussian/Taylor/Work.lean) | The returned bit decides positive semidefiniteness on Hermitian input. [`psd_work`](Gaussian/Taylor/Work.lean) computes the original Boolean on every input, including negation, sampling, interpolation, comparison and halt. |
| [`Gaussian.Exact.RAM.Dyadic.search_work`](Gaussian/Dyadic/Work.lean) | The raw matrix determines the trace, its reduced denominator, the dyadic interval and all comparisons. For height H, [`execute`](Gaussian/Dyadic/Work.lean) bounds the cost through halt by `16n⁴+85n³+376n²+715n+660+H(34n²+98n+136)+23H²`. Only n affects address width. [`approximates`](Gaussian/Dyadic/Work.lean) gives the original 99% bound for nonzero positive semidefinite input. |
| [`Input.trial_test`](Algorithm/TrialTest.lean) | [Every generated candidate](../AlgorithmMath/Discrepancy/Algorithm/Trajectory.lean) has rational comparison operands. The Frontier program reads the two potentials and required decrease from cells 0–2. It accepts equality, writes the flag to cell 3, and halts within 12 instructions at every width of at least four bits. This holds over both ℚ and ℝ. The comparison excludes computing its operands. |
| [`StepCount.counts_bound`](../AlgorithmMath/Discrepancy/Progress/Costs.lean) | Counts stopping checks, levels, candidates and tests along the accepted path. |
| [`StepCount.Halving.prefix_work`](Algorithm/Halving/Work.lean) | Given B, the starting potential and ordered lists of (freeze tag, potential) at each scale, [`execute`](Algorithm/Halving/Work.lean) returns the first passing exponent and position, or a zero position on exhaustion. It computes both thresholds and costs at most 23 + 11 per visited level + 15 per tested candidate through halt. |
| [`Input.round_calls`](Algorithm/RoundWork.lean) | The signing theorem with executions for every update. [`path`](Algorithm/Search/Trajectory.lean) charges at most `29 checks + 11 scales + 15 tests + j P` for j updates. [P](Algorithm/RoundLevels.lean) covers direction selection once per update, a freeze scan and both orientations at every scheduled exponent, even those skipped after acceptance. The total budget `roundTime B` is at most `700000029(B+1)⁷⁰`. |

This is a sum of call budgets for the original operation counts. Each program runs through halt on its own input at a sufficient width. The caller supplies the active coordinates, the ordered weight, Jacobian and energy arrays, and the two types of potential input (the current value and ordered tagged candidate values). Each selected position determines the actual next state, including ties.

An end-to-end signing program would also need to construct these data, evaluate the potentials, route intermediate results and reconstruct signs. The mathematical states use changing index types and a reconstruction function. The generator uses classical choices of rational representatives and certified branches. The search counts do not bound this work or give bit complexity.

## Verification

From the repository root, use the [project toolchain](../README.md#build-and-audit). The default build runs the [exact arithmetic checks](../AlgorithmTests/Discrepancy/Rational.lean). To repeat the checks for this library and replay its declarations with their Frontier dependencies, run

```sh
lake build Discrepancy AlgorithmTests.Discrepancy
lake env lean -DwarningAsError=true AlgorithmTests/Discrepancy/Rational.lean
lake env lean --run Replay.lean Discrepancy
```

[`Audit.lean`](../Audit.lean) checks the axiom dependencies of all project libraries after a full build.
