# RealRAM

Lean 4 proofs of correctness and running time for finite, uniform, structured Real RAM programs. Start with [the worked examples](RealRAM/Examples.lean) and [the design notes](DESIGN.md).

## Phase 1 graph optimization

Use `import RealRAM` for the [four verified algorithms and their exact tests](ROADMAP.md#phase-1). All four programs start from a weighted edge list. The bounds count structured RAM steps, including scratch initialization and output recovery.

| Entry point | Result | Worst-case work |
| --- | --- | --- |
| [`Cut.score_linear`](RealRAM/CutEval.lean) | Boundary capacity, smaller side size and expansion for a nonempty proper side | O(m + n) |
| [`Smoothing.program_error`](RealRAM/Smoothing.lean) | A geometric Euclidean error bound after k updates, with the step size computed from weighted degrees | O((k + 1)(m + n + 1)) |
| [`Sweep.program_spec`](RealRAM/SweepSort.lean) | Best strict threshold cut on either side of a median for nonconstant scores | O(m + n log n) including sorting |
| [`Electrical.dense_bound`](RealRAM/ElectricalComplexity.lean) | Voltages, signed currents and escape mass via an exact shifted solve | O(n³ + m + 1) including setup |

For a short example of composing algorithms, [`Sweep.scored_spec`](RealRAM/SweepScore.lean) pays to copy the winning indicator into the evaluator's input bank and proves that both the indicator and its score survive. [`PhaseOneChecks.path_scored`](RealRAM/PhaseOneChecks.lean) verifies the whole sequence on a four-vertex path.

## Uniform sparsest cut

Use `import UniformCut` for [uniform sparsest cut by pricing random walks](UniformCut/README.md). [The reference theorem](UniformCut/Reference.lean) bounds the probability of timeout or a poor cut on a `RealRAM.Graph`. The library also verifies RAM programs for [scoring a vertex list](UniformCut/ListScore.lean), [sorting and sweeping](UniformCut/SweepRAM.lean) and [solving a shifted Laplacian system](UniformCut/DenseSolve.lean). The [near-linear work bound](UniformCut/Complete.lean) assumes efficient routing setup and sparse solves.

## Nonuniform sparsest cut

Use `import NonuniformCut` for the [integrality-gap proof and rational rounding algorithm](NonuniformCut/README.md). `SC.graph_integrality_gap` takes two `RealRAM.Graph` edge lists, one for capacities and one for demands. [The graph interface](NonuniformCut/Graph.lean) reuses the sparse matrix and cut-energy proofs. The rounding algorithm uses the [uniform sweep](UniformCut/Sweep.lean) for its coarea argument and takes a certified rational SDP point when no zero-cost cut exists. See [the executable examples](NonuniformCut/Examples.lean).

## Low-rank matrix discrepancy

Use `import Discrepancy` for the [signing theorem and rational rounding algorithm](Discrepancy/README.md). [`MatrixDiscrepancy.signing_operatorNorm`](Discrepancy.lean) bounds the discrepancy of Hermitian matrices in terms of rank and variance. [`Input.round_correct`](Discrepancy/Column.lean) bounds the search for rational inputs. The [row selection](Discrepancy/RowSelect.lean) and [interpolation](Discrepancy/Charpoly.lean) proofs use the dense RAM programs. See the [executable examples](Discrepancy/Examples.lean).

## Build and audit

The project pins Lean and Mathlib to `v4.26.0-rc2`. The Lake manifest pins the transitive dependencies. The Nix shell supplies the upstream Lean and Lake binaries with release hashes checked. On a fresh checkout, run

```sh
nix-shell
lake exe cache get
lake build
lake env lean Audit.lean
```

The cache step is optional if the dependencies have already been built. The default build includes `RealRAM`, `Discrepancy`, `UniformCut` and `NonuniformCut`. [Audit.lean](Audit.lean) prints the kernel axioms for selected results and checks transitive dependencies across the project. The audit exits with an error if it finds any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

After building, run `lake env lean --run Replay.lean UniformCut` for a fresh kernel check of `UniformCut` and its imported `RealRAM` modules. Omit the library argument to check `Discrepancy` and its dependencies.

## A composition proof

A layout tells Lean which cells represent a mathematical value. If the first program produces exactly the layout the next program needs, the time bounds add.

```lean
import RealRAM
open RealRAM

example {α β γ : Type} {A : Rep α} {B : Rep β} {C : Rep γ}
    {f : α → β} {g : β → γ} {T : α → ℕ} {U : β → ℕ}
    (hf : ComputableInTime A B f T) (hg : ComputableInTime B C g U) :
    ComputableInTime A C (g ∘ f) (fun x => T x + U (f x)) :=
  hg.comp hf
```

For example, `PairInput.squared_sum` computes the sum once and passes the same bank as both arguments to the dot product. `Triple.times` gives a loop with cost `count.cost + 1 + k * (c + 2)` from an invariant and a body proof with budget c. See `Solver.program_spec` for the full application. `energy_of_sum` connects addition, edge-list multiplication and the inner product in one proof.

For a represented endomorphism, the same rule is available directly on the existential predicate.

```lean
import RealRAM
open RealRAM

example {α : Type} {A : Rep α} {step : α → α} {c : ℕ}
    (h : ComputableInTime A A step (fun _ => c)) (k : ℕ) :
    ComputableInTime A A (step^[k]) (fun _ => 2 + k * (c + 2)) :=
  h.fixed k
```

Use `ComputableInTime.iterate` for an input-dependent count. It requires a proof that the program can read the count and a bound on each reachable step. The small [`ram_time` tactic](RealRAM/Automation.lean) tries composition, fixed iteration and sequencing using local hypotheses. In the first example, `by ram_time` also closes the goal.

## Scope

| Module | Results |
| --- | --- |
| [Machine](RealRAM/Machine.lean) | Finite syntax, total semantics, exact costs, zero-cost preservation |
| [Rules](RealRAM/Rules.lean) | Sequencing, branches, bounded loops, early stopping, potential and recurrence bounds |
| [Complexity](RealRAM/Complexity.lean) | Relational and functional specifications, explicit preconditions, shared inputs, filter-based big O and a soft-O predicate |
| [Kernels](RealRAM/Kernels.lean) | Tabulation and scatter-add with memory preservation |
| [Vector](RealRAM/Vector.lean) and [Extrema](RealRAM/Extrema.lean) | Initialize, copy, scale, coordinatewise arithmetic, inner product, squared norm, minimum and maximum on nonempty vectors |
| [Dense](RealRAM/Dense.lean) | Row-major addition, scaling, transpose, trace, matrix-vector and matrix-matrix products |
| [Elimination](RealRAM/Elimination.lean), [Inverse](RealRAM/Inverse.lean) and [Cubic](RealRAM/Cubic.lean) | Gauss–Jordan elimination on the normal equations, inversion and solving for nonsingular matrices in O(n³) |
| [GaussJordan](RealRAM/GaussJordan.lean) and [Regularity](RealRAM/Regularity.lean) | Executable inversion over ordered fields, agreement with the RAM solver, singularity and row independence tests |
| [Sparse](RealRAM/Sparse.lean) and [Transpose](RealRAM/Transpose.lean) | Coordinate-list product, transpose by view or physical copy, diagonal application |
| [Graph](RealRAM/Graph.lean) and [SimpleGraph](RealRAM/SimpleGraph.lean) | Weighted degrees, incidence and its transpose, Laplacian application, quadratic form, flow energy and a Mathlib graph bridge |
| [Refinement](RealRAM/Refinement.lean) | Conditional approximation and runtime for consistent Laplacian systems |
| [Interfaces](RealRAM/Interfaces.lean) | Two-stage contracts for linear and Laplacian solves, top eigenvectors and sparsification |
| [Examples](RealRAM/Examples.lean) | Uniform vector and graph complexity results and a conditional solver theorem |

The machine charges separately for each arithmetic operation, address computation, memory access and control decision. Its exact reals are mathematical values. Arbitrary Lean functions cannot appear in the instruction syntax. Free projections are possible only when the selected value is already represented. The results are relative to the stated input and output layouts.

The linear-time vector and graph results include constant setup costs. Dense products also charge for initializing the output when the contracted dimension is zero. A coordinate list counts stored entries, including duplicates. Its transpose view reuses the existing storage with swapped roles. `COO.transpose_copy` copies the three arrays and swaps the header dimensions in place.

**Conditional results.** A `Solver` supplies uniform preparation and query code with proofs of cost, preservation and contraction. For every solution z of Lz = b, `Solver.refinement` bounds the error by 2⁻ᵏ times the initial energy seminorm. `SystemInput.iterations_O` bounds the iteration cost by O(k(T_S + m + n)) for eventually nonempty instances. `Solver.runtime` includes preparation and initialization. No efficient solver, eigenvector algorithm or sparsifier is postulated.

**Open work.** The time theorems apply to the structured RAM. A simulation by a flat machine, a dense solver for rank-deficient inputs and automatic discovery of intermediate layouts remain open. See [DESIGN.md](DESIGN.md) for the assumptions, source review and next steps.
