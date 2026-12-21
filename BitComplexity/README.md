# Bit complexity

These results distinguish exact arithmetic instructions, Boolean stream input and tape transitions. The matrix and graph kernels do not import this library.

For pure bit bounds use [`BitComplexity.IntegerDot`](IntegerDot.lean) and [`BitComplexity.Fraction`](Fraction.lean). The [topic index](../docs/TOPICS.md#bit-complexity) lists the tape programs and their charges. [Division](Tests/Fractions.lean) illustrates how to use a width bound with a value theorem.

## Signed integer dot product

[Small](IntegerDot.lean) bounds each input magnitude by a strict power of two. Partial sums on arbitrary subsets have at most `2b + clog₂(n+1) + 2` signed bits. The fixed-width sign and magnitude encoding is injective on that domain.

[The stream](StreamingDot.lean) consists of pairs. Each pair has a sign symbol, the first magnitude most significant bit first, a separator, the second magnitude and a separator. Magnitudes can have different lengths. The [arithmetic invariant](BitMachine.lean) describes one shift, carry or restoration step at a time.

[The finite controller](Controller.lean) is a CSLib `Turing.MultiTapeTM`. It starts with the read-only input and six blank work tapes. [Stack.two](StackStep.lean) proves each simultaneous edit by two actual machine actions. [The transition proof](Transitions.lean) accounts for input movement, including the final blank. [tapeDot](TapeDot.lean) gives a halted run from `Cfg.init` within

```
146 (n + 1) (b + clog₂(n + 2))²
```

ticks. Work tapes 2 and 3 hold the positive and negative accumulators in little-endian order. The answer is their difference, as in the original output convention. No conversion to a single signed binary string is claimed.

[sameDot](DotAgreement.lean) relates that run to the [Frontier rational program](../MatrixAlgorithms/RationalDot.lean) on two length-prefixed vectors. Each bound starts with its stated input. Neither includes a conversion between representations.

## Fraction growth

[Fraction](Fraction.lean) tracks unreduced integer numerators and positive denominators, including the total inverse convention at zero. Its size lemmas apply to the displayed arithmetic rules. Repeatedly squaring 2 for k steps needs 2^k + 1 numerator bits even with denominator one. A Frontier field cell has no such height bound.

## Wire execution

A [prefix code](Wire.lean) represents products by concatenation, and lists and unary naturals with a tag before each item and a final zero. A scan routes each bit to zero, one or two temporary tapes. Rewinding restores the selected values in order. [The compiler](Control.lean) gives each fixed scan, branch and loop finitely many labels. The [transition proof](Translate.lean) includes the final tag and all scratch-tape motion.

For log L, each entry j contributes 2(3j+1) to `ticks L`. [The compiled machine](WireMachine.lean) has a binary alphabet and three work tapes. If the original work-tape computation takes k ticks, the run on the standard read-only input and write-only output takes exactly

```
k + 4 * input.length + 2 * output.length + 4
```

ticks through halt. [Proc.computes](Certificate.lean) proves CSLib's `ComputesInTimeAndSpace` from an input-size bound alone. For input size N and the structural envelope U = `limit code N`, time is at most T = 2U + 4N + 4 and space is at most 3(T+1). The bound need not be polynomial.

The retained routing instructions, scan log and structural envelope are specific to this prefix code. Frontier's `GenericRAM.Simulation.Turing` supplies a finite-state step theorem given separate native scalar certificates. Its address encoding, sparse-memory representation and costs do not supply these prefix-code bounds. CSLib provides the actual machine, configuration, transition semantics and resource definitions here. The old custom tape type, motion relation and separate executable runner have been removed.

## Frontier program simulation

[Wire.RAM.transfer](Transfer.lean) takes a successful execution of an assembled Frontier rational program and returns the same final store and selected register, with a proof for the real image. The input cursor consists of the starting program counter and two finite association lists for registers and memory. Each entry contains a key, a tag, a word and three unary fraction components. New writes are prepended. Earlier bindings may be shadowed. Unwritten cells read as word zero.

[The dispatch proof](DispatchStep.lean) checks each instruction against Frontier semantics. The program counter selects the instruction. A live bit tells the tape loop whether to continue. Halt returns the final dictionaries and the selected register number. For a field literal the constant code contains its numerator and denominator. The remaining data are read from the tapes. The compiler uses no execution trace, width or time input. Successful execution supplies the tag, denominator, address and word-width facts needed by the proof. No particular behavior is claimed on a source fault or divergent run.

[table_time](SizeBound.lean) gives a native CSLib resource bound on the whole simulation. The bound uses the initial program counter, the number of dictionary entries, widths of the input components, and a bound on the number of Frontier steps including halt. [budget](Simulation.lean) iterates the dispatch cost envelope that many times and charges both preparation and extraction. The full log bound also holds without an advance bound on intermediate heights.

## Comparing the two tape algorithms

[compiledDot](DotTime.lean) supplies the two length-prefixed arrays from [WireDot](WireDot.lean). No program counter, addresses, registers or intermediate values are part of this input. [initCode](WireInput.lean) constructs the indexed store by a fold and [retrieveCode](FirstCell.lean) follows the returned pointer.

For n coordinates of magnitude below 2^b the input has at most N = 2(n+1)(n+6+2^b)+1 bits. The wire time bound is twice the structural budget for 9n+11 Frontier steps plus 4N+4. [twoMachines](DotTime.lean) gives both CSLib executions and proves equality of the numerical answers. Their encodings and prices differ. [WireChecks](WireChecks.lean) checks the empty dot product, signed cancellation and a program that divides 2/3 by 5/7 and tests the result against 1. It verifies denominator 15 and both stored cells on the compiled execution.
