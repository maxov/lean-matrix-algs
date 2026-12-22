module

public import Algorithms.Foundations.Probability
public import Algorithms.Foundations.Recursion.TailRec
public import Algorithms.Machine.Algebraic.Allocation
public import Algorithms.Machine.Algebraic.Negation
public import Algorithms.Machine.Algebraic.Region
public import Algorithms.Machine.Algebraic.Routine
public import Algorithms.Machine.Algebraic.Search
public import Algorithms.Machine.Algebraic.Stride
public import Algorithms.Machine.Algebraic.Transfer
public import Algorithms.Machine.Denominator.Work
public import Algorithms.Machine.RAM.Bounds
public import Algorithms.Machine.Memory.Footprint
public import Algorithms.Machine.Memory.Peak
public import Algorithms.Machine.RAM.Recursion
public import Algorithms.Machine.RAM.Registers
public import Algorithms.Machine.Randomness.Online.Tally
public import Algorithms.Machine.Randomness.Online.Rejection
public import Algorithms.Machine.Randomness.Online.Space
public import Algorithms.Machine.Randomness.Online.Expectation
public import Algorithms.Machine.IntegerSearch.Floor
public import Algorithms.Machine.IntegerSearch.Count
public import Algorithms.Machine.Rational.Block
public import Algorithms.Machine.Randomness.Sampling.Law
public import Algorithms.Machine.Randomness.Sampling.Prefix
public import Algorithms.Machine.Randomness.Sampling.SharedTape
public import Algorithms.Machine.Randomness.Sampling.Words.Client
public import Algorithms.Machine.Randomness.Sampling.Weighted.Law

/-!
# Verified programs on CSLib Frontier

`RAMLib.Program` proves instruction-set independent rules. `GenericRAM`
tracks register and memory effects. `Algebraic` specializes these to
field operations, arrays and encoded results. Follow `Algebraic.Negation`
for a first program and `Sampling.Law` for a probabilistic contract.
-/
