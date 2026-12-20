# Structured Real RAM

[Machine](RealRAM/Machine.lean) fixes the scalar type to Mathlib's exact ℝ.
Arithmetic is unit cost, including division with `x / 0 = 0`. Naturals are
unbounded. There are no arbitrary real literals, callbacks, or conversions
from reals to addresses. Mathematical functions and budgets live in proofs.

A `Program` is a finite `Cmd 0`. In `Cmd d`, counter references have type
`Fin d`. Index zero refers to the innermost counted loop. A loop evaluates
its bound once and runs at indices 0 through bound minus one. A `block`
runs closed code with a fresh counter environment and the caller's memory.
Natural and scalar banks are disjoint. Each instruction names its bank
statically and computes the cell index at runtime.

## Exact measurements

`run p e s` returns the final memory and a `Usage`. Each occurrence of an
expression tree is charged separately. The table gives the step count.

| Operation | Steps |
|---|---|
| Natural literal, scalar zero or one, counter lookup | 1 |
| Load | address + 1 |
| Natural-to-real cast | operand + 1 |
| Addition, subtraction, multiplication, real division | left + right + 1 |
| Equality or strict order on either sort | left + right + 1 |
| Store | address + value + 1 |
| Skip | 0 |
| Sequence | first + second |
| Block | closed body |
| Branch | test + 1 + selected arm |
| Counted loop | bound + 1 + sum of (body + 2) |
| Guarded loop | fuel + 1 + sum of (test + 1) + sum of (executed body + 2) |

Natural subtraction truncates at zero. A guarded loop tests before each
attempt. A true test stops immediately and is charged. Exhausted fuel,
including initial zero fuel, causes no test. The guarded loop exposes no
new counter.

`peakNat` is the maximum executed natural value, initially zero. It includes
bank identifiers, literals, addresses, natural arithmetic results, reads,
writes, cast operands, bounds and counters including the final increment.
It excludes unused cells, untaken paths, real values and resource counters.
[The loop rule](RealRAM/Rules.lean) `Triple.loop_peak` bounds this maximum.
`Triple.withPeak` combines it with a time proof on the same run.

The default instruction set is `Code false`. Existing applications such as
dense inversion and tournament sorting use `Extended d` (`Code true d`).
The extension adds natural quotient and remainder at operand costs plus one,
and scalar min and max at operand costs plus two. Division by zero returns
zero and natural remainder by zero returns the dividend. The mode is static
and shared by both sides of a composition. The trailing `true` in an
`Algorithm`, `ComputableWithin` or `ComputableInO` type identifies this
extension. All examples below use the default instruction set.

## Reading a certificate

[Complexity](RealRAM/Complexity.lean) defines one `Algorithm` as a program
and an `Implements` proof. The proof covers every mathematical input, then
every memory satisfying its input layout. `Triple p e P Q T` proves
`Q s t` for the initial and final memories and bounds the measured steps
by T. `Hoare` is the specialization for a unary final assertion.
[Frame](RealRAM/Frames.lean) guarantees final agreement outside the
allowed tagged banks. Reads and temporary writes require separate analysis.
`Code.frame` gives a conservative region from syntax, including both arms.

A [layout](RealRAM/Layouts.lean) supplies a predicate, a total encoding
and uniqueness. Inspect the predicate too. It determines which values,
metadata, factors or preprocessing the client supplies. Padding in a
totality witness places no constraint on other valid memories. All
unspecified cells may contain arbitrary values. Reinterpreting a live
value through `Algorithm.view` requires a proof about the same cells.
Copies and changes of storage require code and a budget.

`ComputableWithin` hides the program existentially. `ComputableInO` first
requires one such budget on all admissible inputs, then bounds its real
cast by Mathlib's `IsBigO` along the stated filter. The examples below
give pointwise bounds with one constant, so any filter on the indicated
input family works.

## Worked example

Start with [VectorAdd](MatrixAlgorithms/Banked/VectorAdd.lean). Natural cell [0,0] gives
the length n. Scalar banks 1 and 2 contain the input prefixes of length n.

```lean
import MatrixAlgorithms.Banked.VectorAdd
open RealRAM

def addVectors : Program :=
  .forRange (.load 0 (.lit 0))
    (.store 3 (.index 0) (.add (.load 1 (.index 0)) (.load 2 (.index 0))))

example : addVectors = VectorAdd.algorithm.program := rfl

example (a : PairInput) (s : Memory) (h : VectorAdd.inputs.holds a s) :
    (run addVectors emptyEnv s).usage.steps = 3 + 9 * a.n :=
  (VectorAdd.exactRun a s h).2.1
```

The bound read and setup cost three. Per entry the two loads cost four,
addition costs one, the destination and store cost two, and loop control
costs two. `afterK` proves the output prefix and preserves every other
bank. `exactRun` also proves `peakNat ≤ max n 3`, including n = 0.
`undercharge` refutes a smaller budget for this program. `noFreeAddition`
uses a wrong initial destination to rule out every zero-step implementation.

For a client, follow `first` and `twiceAlgorithm`. The first call writes
bank 3. Its frame keeps bank 2, so the pair in banks 3 and 2 is already
the input of the next call. Composition writes bank 4 and gives x + 2y in
at most 6 + 18n steps. The two source banks must differ. The general
`atBanks` kernel also permits overwriting one source.

## One client, two storage conventions

[Bilinear.algorithm](MatrixAlgorithms/Banked/Bilinear.lean) accepts a certified matrix-vector
program with budget M. Both layouts supply r and c in natural cells [0,0]
and [0,1], x in scalar bank 1 and y in scalar bank 2. Bank 3 receives Ax.
[Dot.algorithm](MatrixAlgorithms/Banked/Dot.lean) consumes y and Ax directly, explicitly
initializes scalar [4,0] to zero and accumulates the answer there. The
budget is M(a) + 6 + 12r. `Bilinear.preserves` proves the matrix, both
vectors and metadata survive.

| Supplied data | Matrix-vector budget | Complete bound |
|---|---|---|
| [Dense](MatrixAlgorithms/Banked/DenseBilinear.lean), scalar bank 0 at j + c·i | 3 + r(8 + 17c) | O(rc + r + 1) |
| [Coordinate list](MatrixAlgorithms/Banked/Bilinear.lean), m in natural [0,2], row and column arrays in natural banks 1 and 2, values in scalar bank 0 | 6 + 5r + 15m | O(m + r + 1) |

All dimensions may be zero. Dense rows are initialized even when c = 0.
The coordinate list uses valid `Fin` indices and counts every stored entry,
including zeros and duplicates. Duplicate coordinates contribute by addition.
The sparse claim assumes the list is already available. No conversion from
dense storage is included.

See [regressions](MatrixAlgorithms/Banked/Regression.lean) for syntax checks and concrete
counterexamples. These theorems concern structured RAM steps and natural
values. See [the transfer and bit-cost proofs](PHASE_TWO.md) for bounded
words, finite tapes and rational execution. The [Frontier graph energy
theorem](GraphAlgorithms/Energy.lean) uses the standard exact-real machine.
