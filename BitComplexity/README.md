# Bit complexity

These results distinguish exact arithmetic instructions, Boolean stream input and tape transitions. The matrix and graph kernels do not import this library.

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
