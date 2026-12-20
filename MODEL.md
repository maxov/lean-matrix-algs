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

## Exact time and composition on Frontier

The [addition program](MatrixAlgorithms/VectorCompose.lean) is now an exact-real RAM program. The input is a pair of length-prefixed vectors. The first data range becomes the output. The two length words and all other cells stay intact.

```lean
import MatrixAlgorithms
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic

example (a : Vector.PairInput) (s : D) (w : ℕ)
    (ptr : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (Vector.pairEnc.encode a))
    (wide : 8 ≤ w) (room : (Vector.pairEnc.encode a).length ≤ 2^w) :
    ExecutesSlice (M := real) w (Vector.addProgram.program 0) ⟨0,s⟩
      (vectorEnc.encode (MatrixAlgorithms.Vector.sum a)) (10*a.n+9) :=
  Vector.add_exact ptr input wide room
```

Five instructions set up the pointers, one initializes the counter, each iteration takes ten, two leave the loop, and one halts. The proof uses Frontier’s deterministic execution to exclude a smaller budget for this program. [Two zero-cost counterexamples](MatrixAlgorithms/VectorChecks.lean) apply to all structured blocks, even before charging halt.

The second input remains live, so [`twice_time`](MatrixAlgorithms/VectorCompose.lean) computes x + 2y with one setup and two additions. The [bilinear proofs](MatrixAlgorithms/Bilinear.lean) use the same idea to reuse a matrix product in a dot product. See the [matrix guide](MatrixAlgorithms/README.md) for both layouts and end-to-end instruction counts.
