# Design and trust boundary

## What the theorem means

| Claim | Execution model | Proof |
|---|---|---|
| `GraphAlgorithms.energy_work` and `Cut.capacity_work` | Frontier’s exact-real RAM, one fixed flat program | [RAMLib scan rule](RAMLib/Algebraic/Scan.lean) and [edge scan](GraphAlgorithms/Energy.lean) |
| `GraphAlgorithms.Cut.score_work` | Frontier’s exact-real RAM, including checked division | [Edge and vertex scans](GraphAlgorithms/Balance.lean) and [score output](GraphAlgorithms/CutScore.lean) |
| `MatrixAlgorithms.Richardson.solve_approx` | Frontier’s exact-real RAM with one scratch vector | [Instruction bound and conditional error estimate](MatrixAlgorithms/RichardsonWork.lean) |
| `RealRAM.Algorithm` | Structured code on banks with exact charges, including address arithmetic | [Interpreter](RealRAM/Machine.lean) and [contracts](RealRAM/Complexity.lean) |
| `RealRAM.Flat.algorithm` and `Flat.everyTape` | Frontier’s assembler instantiated with the bank and tape instructions | [Deterministic transfer](RealRAM/FlatTransfer.lean) and [randomized transfer](RealRAM/FlatSampler.lean) |

In the first row, Frontier’s `RealComputableInO` quantifies over every allowed width at which the encoded input fits. The price parameter is the number of stored edges. The input contains a length, the triples (source, destination, weight), a vector length and the vector entries. Reading vertex entries by index avoids an initial pass over isolated vertices. Building this representation from a different layout would require a separate conversion proof.

A second pass over the supplied membership vector gives the full cut score in O(m + n + 1). The [uniform cut application](UniformCut/CutEval.lean) and [nonuniform cut application](NonuniformCut/Graph.lean) reuse those existing programs through mathematical equalities. The [view rule](RAMLib/Algebraic/Function.lean) requires identical cell contents for both input and output, so a new mathematical description cannot hide a data conversion.

The banked compiler translates expressions, loops and random draws to [Frontier structured code](https://github.com/cslib-community/cslib-frontier/blob/552d1a36b4bb772c8cdf26274efcee06ea9d190d/CslibFrontier/Computability/Program/Structured.lean). Frontier’s [assembly theorem](https://github.com/cslib-community/cslib-frontier/blob/552d1a36b4bb772c8cdf26274efcee06ea9d190d/CslibFrontier/Computability/Program/Assemble.lean) proves that control flow and instruction counts survive translation to flat jumps. The [register proof](RealRAM/FlatBalance.lean) bounds stack occupancy at every reachable program counter.

The standard exact-real model uses a single tagged memory and can fault on arithmetic such as division by zero. Banked programs use two address components, total division, truncated natural subtraction and an optional external bit tape. A banked transfer theorem alone gives no execution guarantee on the standard exact-real machine. The [source model](MODEL.md) specifies the cost of each operation. `Triple p e P Q T` proves the postcondition and time bound for the same execution from every memory satisfying P.

## Representations and sharing

A `Layout` relates logical values to memory. Both input and output layouts require totality and uniqueness. These checks rule out two vacuous contracts. A representation can still encode extra information or use an expensive interpretation. Every bound is relative to the named layout. Initial encoding and final mathematical observation are external. If an intermediate requires a new layout, compose a conversion program and pay its cost. Neither the output type nor a mathematical equality changes memory.

`RAMLib.zero_cost` and `MatrixAlgorithms.Vector.dot_not_free` illustrate the distinction. Free code cannot even initialize an arbitrary scalar to the dot product of two empty vectors. Projections may be free on already shared storage. Pairing and let-binding require proofs about which values survive each step. A proof continuation in `Hoare.bind` sees the intermediate memory, but the second program is fixed before that memory is quantified.

`Frame W s t` protects all banks outside the tagged region W. The specialized `ScalarFrame b s t` used by streaming kernels protects every natural cell and every scalar bank other than b. The prefix invariant for `tabulate_spec` also protects each current cell until it is read. This makes pointwise updates safe in place. Scatter contributions have a stronger read obligation because previous iterations may have written the same address. `scatter_spec` accounts for both evaluations of the destination expression.

## Dense elimination

[`Elimination.inverse`](MatrixAlgorithms/CheckedInverse.lean) implements Gauss–Jordan reduction of the augmented matrix [Aᵀ A | Aᵀ] for a real square matrix A. The working block X follows the input. The left block is always X A. An iteration computes only its current column v in a temporary vector and performs the simultaneous update

    Xᵢ ← Xᵢ + ((δᵢₖ − vᵢ) / vₖ) Xₖ.

The program writes the new rows to a second square buffer, then copies them back before the next pivot. The operation normalizes the pivot row and clears all other entries of the column. The proof maintains both that the completed columns are identity columns and that X − Aᵀ annihilates any vector orthogonal to the corresponding columns of A. The latter implies the pivot is the squared norm of the pivot row. For invertible A, a zero pivot would contradict the pairing of that row with the corresponding row of A⁻¹. The proof uses A⁻¹ only as a mathematical witness. No inverse is stored in the input.

The running product of the pivots starts at one. All divisions are guarded. At the end the machine normalizes the product to a success bit in register 7 and scales the working block by it. Singular matrices therefore return zero. For invertible matrices the [solver](MatrixAlgorithms/SolveWork.lean) returns the unique solution. The assembled bounds including halt are 48n³ + 23n² + 23n + 36 for inversion and 48n³ + 37n² + 27n + 41 for solving. These proofs assume exact arithmetic. They give no floating-point stability guarantee.

[`Dense.gramCheck`](MatrixAlgorithms/Gram.lean) reads an m by d table, forms its transpose and row Gram matrix, and returns the success bit as a scalar. It tests row independence in 51 + 11dm + 23m + 27m² + 20m²d + 48m³ instructions, including halt. Input, transpose, product and elimination scratch occupy disjoint slices.

[`Elimination.gaussJordan`](MatrixAlgorithms/GaussJordan.lean) uses the same reduction invariant for executable arithmetic over ordered fields. It stops at a zero pivot and returns the zero matrix, matching Mathlib's inverse convention. `Elimination.solve_cast` proves that the RAM solve on a nonsingular matrix returns the same solution after casting to the reals. The [discrepancy library](Discrepancy/README.md) applies this to rational interpolation and uses the Gram test to select independent constraints.

## Refinement

Header cells 0, 1 and 2 contain n, m and k. Natural banks 1 and 2 hold the endpoints. Real banks 0 through 4 hold conductances, b, x, the residual and the correction. A solver chooses its other storage. Its prepared state must survive writes to banks 2 through 4. The client reads k once after preparation and initialization.

For any exact solution z, the residual is L(z − x). The solver is only invoked on the range of L. Subtracting z after the update gives S(L(z − x)) − (z − x). Contraction and symmetry of the energy seminorm give the step bound. Induction from zero yields

    ‖x_k − z‖_L ≤ (1/2)^k ‖z‖_L.

No choice of gauge or unique solution is required. The squared seminorm is the sum of nonnegative weighted squared edge differences. A zero-energy error may be nonzero as a vector. The input representation never stores z.

The exact upper bound in `Solver.totalTime` is

    prepTime + (3 + 5n) + 3 + k (queryTime + 40m + 25n + 17).

The two scatter passes recompute the flux. This trades a constant factor for avoiding an m-cell temporary. The expression handles k = 0 and empty graphs. The asymptotic theorem absorbs the additive per-iteration constant when n is eventually positive. For zero vertices the explicit bound remains valid.

## Outstanding work

The register bound covers temporary stacks. Peak live array storage, conversion between arbitrary input layouts and guarantees for rounded arithmetic need separate proofs. See [the solver guide](SPARSE_SOLVER.md) for the remaining assumptions on sampled solves.
