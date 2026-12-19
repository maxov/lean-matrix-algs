# Design and trust boundary

## What the theorem means

The unit of verification is a finite `Cmd`. Its denotation `p.run e s` returns a final memory and a natural number. The only way to specify the machine work is to construct syntax. The evaluator is a total mathematical function, using exact Mathlib reals. It is noncomputable as Lean code. There is no claim about wall time, floating point, or the evaluation cost of Lean terms.

`Triple p P Q T` quantifies over **every** initial memory satisfying P. It proves Q on the actual final memory and bounds the actual cost by T. In particular, clients cannot silently assume cleared scratch space. A theorem at a fixed dimension is useful for verification, but by itself does not prove uniformity. In `SolvableInTime`, one existential program precedes the universal quantifier over all inputs, including the dimensions. See `SystemInput.solve_time` for that quantifier order.

## Prior art and choices

I inspected the following sources before choosing the model. These links describe related work. Only Mathlib and its dependencies are in the build.

* [Mathlib asymptotics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Asymptotics/Defs.html) provides the filter-based `Asymptotics.IsBigO` used here. Finite sums, `dotProduct`, `Matrix.mulVec`, `diagonal`, `trace` and `finProdFinEquiv` supply the mathematical specifications. [SimpleGraph.LapMatrix](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/LapMatrix.html) treats simple graphs via degree and adjacency. Our edge list allows parallel edges, loops and real weights. We use a weighted incidence factorization. `Graph.simple_spec` transfers the product theorem whenever the two-orientation weight sum equals the simple graph’s adjacency matrix.
* CSLib's [TimeM](https://github.com/leanprover/cslib/blob/main/Cslib/Algorithms/Lean/TimeM.lean) explicitly trusts cost annotations. It is convenient for counting selected operations, but a trusted annotation does not meet the machine-work requirement. Its [WordRAM](https://github.com/leanprover/cslib/blob/main/Cslib/Computability/Machines/WordRAM/Defs.lean) separates fixed programs from width-indexed bit-vector states. This suggested keeping all dimensions out of program construction.
* Frontier's [GenericRAM](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/GenericRAM/Defs.lean) is a promising compilation target. It has flat instructions, configurable operations, address extraction, partial execution and step counts. Its [algebraic model](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/GenericRAM/Algebraic.lean) already includes exact reals with bounded natural words, one-way injection, rational constants and faults. We adopted the separation of scalar and address operations. [WordRAM.Time](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/WordRAM/Time.lean) separates width-dependent and uniform decision predicates and makes input admissibility explicit. This library requires uniform code, allows arbitrary relations and checks input existence. The inspected Frontier and CSLib heads target later Lean releases than the locally cached Mathlib. Porting the entire flat machine layer would add substantial dependencies and still require proofs about frames, loops and output representations.
* Algolean's [query-combinator design](https://github.com/Shreyas4991/Algolean#readme) is useful when the target quantity is query count. Unrestricted pure results and continuations alone cannot certify total RAM work. Its [WordRAM Computes](https://github.com/Shreyas4991/Algolean/blob/main/Algolean/Problems/WordRAM/Computes.lean) separates a represented mathematical function from fixed code and composes via an intermediate layout. That distinction is especially useful here. We use first-order expressions and lexical counters to also restrict computation between memory operations.

The principal tradeoff is between a verified compiler to flat code and direct verification of the structured model. The latter gives short, reusable invariant proofs now. The RAM time theorems use the **structured model** directly. Algorithm libraries also report mathematical counts, such as the [number of trials](Discrepancy/Costs.lean) in the discrepancy search. Only a proof about a program's execution charges for its memory accesses and control flow.

## Machine specification

* A memory consists of two banks of arrays indexed by pairs of naturals. More precisely, each sort has a family of arrays, with a literal bank number and a computed cell index. Only finitely many bank names occur in one program. Memory is total. Reads outside a represented prefix see arbitrary pre-existing data. There is no allocation or array-length oracle. A store changes one cell. A client must initialize each required cell, and may reuse scratch between phases.
* Natural literals and the real constants zero and one are available. Each literal and each lexical loop-index reference costs one. Index zero denotes the innermost counter, and absent counters read as zero. The depth is fixed in the syntax. Natural addition, truncated subtraction, multiplication, quotient, remainder and injection into the reals each cost one after their operands. Naturals are unbounded. This is a strong unit-cost address model, particularly for programs that repeatedly square an integer. There is no floor, real-to-address conversion, or arbitrary real literal.
* Exact real addition, subtraction, multiplication and division each cost one after their operands. Min and max cost two for comparison and selection. Division is total as in Lean. A zero divisor gives quotient zero for either sort, and natural remainder by zero returns the dividend. Algorithms needing field cancellation must establish nonzero divisors. Square root in a specification is not an instruction.
* Every load charges for its address plus one. Every store charges for its address, its right-hand side and one write. Repeated subexpressions are charged each time. Tests use strict order on either sort with one comparison after the operands. Conditional execution adds one branch and executes only the selected arm.
* Skip, sequencing and lexical blocks have zero structural overhead. A block hides the surrounding counters and shares all memory. A counted loop snapshots its bound, charges its expression cost plus one setup unit, then two units per iteration in addition to the body. The bounded early-exit form checks its test before each attempted iteration, pays a branch even on early exit and performs no test at exhausted fuel. It does not introduce an index. There is no unbounded recursion primitive.
* An instruction-level simulation would have to allocate registers for expression trees and counters, encode the banks, bound address and intermediate word sizes, match division and underflow conventions with guards, and prove time overhead and output correspondence. Unbounded addresses preclude claiming a fixed-width simulation for all programs. The direct kernel proofs do not establish that simulation.

## Representations and sharing

A representation is a predicate on a logical value and a memory. `SolvableInTime` requires a representation for every admissible input and a single-valued output interpretation. These checks rule out two vacuous contracts. A representation can still encode extra information or use an expensive interpretation. Every bound is relative to the named layout. Initial encoding and final mathematical observation are external. If an intermediate requires a new layout, compose a conversion program and pay its cost. Neither the output type nor a mathematical equality changes memory.

`Cmd.unchanged_of_free` and `PairInput.dot_not_free` illustrate the distinction. Free code cannot even initialize an arbitrary scalar to the dot product of two empty vectors. Projections may be free on already shared storage. Pairing and let-binding require proofs about which values survive each step. A proof continuation in `Triple.bind` sees the intermediate memory, but the second program is fixed before that memory is quantified.

`Frame b s t` protects every natural cell and every real bank other than b. The prefix invariant for `tabulate_spec` also protects each current cell until it is read. This makes pointwise updates safe in place. Scatter contributions have a stronger read obligation because previous iterations may have written the same address. `scatter_spec` accounts for both evaluations of the destination expression.

## Dense elimination

`Dense.inverse` implements Gauss–Jordan reduction of the augmented matrix [Aᵀ A | Aᵀ] for a nonsingular real square A. It stores the right block X in bank 2. The left block is always X A. An iteration computes only its current column v in bank 3 and performs the simultaneous update

    Xᵢ ← Xᵢ + ((δᵢₖ − vᵢ) / vₖ) Xₖ.

The program writes the new rows to bank 4, then copies them back before the next pivot. The operation normalizes the pivot row and clears all other entries of the column. The proof maintains both that the completed columns are identity columns and that X − Aᵀ annihilates any vector orthogonal to the corresponding columns of A. The latter implies the pivot is the squared norm of the pivot row. A zero pivot would contradict the pairing of that row with the corresponding row of A⁻¹. The proof uses A⁻¹ only as a mathematical witness. No inverse is stored in the input.

The verified upper bounds are 75n³ + 22n² + 23n + 9 for inversion and 75n³ + 43n² + 28n + 18 for solving by the computed inverse. These are exact-real results. Forming normal equations is not a numerical-stability recommendation. Both programs require nonsingularity. The graph algorithm below handles consistent singular Laplacians separately.

[`Dense.checkedInverse`](RealRAM/Regularity.lean) also handles singular inputs. It multiplies the pivots in bank 6, starting at one. A zero pivot leaves the product at zero for the rest of the loop. Dividing the product by itself gives a success flag in cell 0 of bank 6. A one certifies that bank 2 holds the inverse. This costs at most 75n³ + 22n² + 30n + 19 steps, including the flag. `Dense.gramCheck` takes an m by d matrix in bank 7, builds its row Gram matrix and reports whether the rows are independent.

[`Dense.gaussJordan`](RealRAM/GaussJordan.lean) uses the same reduction invariant for executable arithmetic over ordered fields. It stops at a zero pivot and returns the zero matrix, matching Mathlib's inverse convention. `Dense.solve_cast` proves that the RAM solve on a nonsingular matrix returns the same solution after casting to the reals. The [discrepancy library](Discrepancy/README.md) applies this to rational interpolation and uses the Gram test to select independent constraints.

## Refinement

Header cells 0, 1 and 2 contain n, m and k. Natural banks 1 and 2 hold the endpoints. Real banks 0 through 4 hold conductances, b, x, the residual and the correction. A solver chooses its other storage. Its prepared state must survive writes to banks 2 through 4. The client reads k once after preparation and initialization.

For any exact solution z, the residual is L(z − x). The solver is only invoked on the range of L. Subtracting z after the update gives S(L(z − x)) − (z − x). Contraction and symmetry of the energy seminorm give the step bound. Induction from zero yields

    ‖x_k − z‖_L ≤ (1/2)^k ‖z‖_L.

No choice of gauge or unique solution is required. The squared seminorm is the sum of nonnegative weighted squared edge differences. A zero-energy error may be nonzero as a vector. The input representation never stores z.

The exact upper bound in `Solver.totalTime` is

    prepTime + (3 + 5n) + 3 + k (queryTime + 40m + 25n + 17).

The two scatter passes recompute the flux. This trades a constant factor for avoiding an m-cell temporary. The expression handles k = 0 and empty graphs. The asymptotic theorem absorbs the additive per-iteration constant when n is eventually positive. For zero vertices the explicit bound remains valid.

## Automation and extensions

`ram_time` runs bounded theorem search over local hypotheses and compositional rules. Examples in `Automation.lean` test composition and nested sequences. The approach works when intermediate layouts and exact bounds unify. A future attribute-based registry could index rules by operation and layout. Choosing scratch banks, invariants or a potential still needs client information.

A flat compiler and a verified word-size analysis remain open. Other extensions include rank-revealing elimination, conversion between sparse layouts and concrete solver implementations. The recurrence comparison theorem proves a cost bound from a recurrence and a majorant. It does not implement recursion. The soft-O predicate uses an explicit size map and an existential natural power of 1 + floor(log₂(size + 1)). Its current closure API includes lifting an ordinary big-O certificate.
