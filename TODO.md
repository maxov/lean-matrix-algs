# RealRAM TODO

Section 6 of the RealRAM spec lists four extensions to the
[structured Real RAM model](MODEL.md). Each needs its own Lean theorems.

## Bounded words and flat RAM

- [ ] Define checked execution with fixed-width natural words and prove agreement with the structured interpreter when all values fit.
- [ ] Prove a flat RAM simulation that preserves the output and bounds the execution overhead explicitly.

## Random tapes and verified samplers

- [ ] Define how programs consume a random tape and verify the distributions produced by samplers.
- [ ] Prove separate guarantees for expected running time, runtime tails, and probability of correctness.

## Peak workspace and amortized analysis

- [ ] Track allocation and release during execution and prove a bound on peak live workspace.
- [ ] Build on the [potential-function loop rules](RealRAM/Rules.lean) to prove amortized bounds across sequences of operations.

## Rational and rounded arithmetic

- [ ] Prove that exact rational execution simulates the real program on rational inputs and bound the bit lengths of intermediate values.
- [ ] Verify a rounded implementation against an explicit approximation contract.

## Existing compatibility instructions

The [machine](RealRAM/Machine.lean) already supports natural quotient
(`quot`), natural remainder (`rem`), scalar minimum (`min`), and scalar
maximum (`max`) through `Extended d`. The core `Cmd d` excludes them.
