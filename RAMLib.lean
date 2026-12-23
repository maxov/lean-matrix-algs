module

public import Foundations.Probability
public import Foundations.Recursion.TailRec
public import Computation.Algebraic.Allocation
public import Computation.Algebraic.Negation
public import Computation.Algebraic.Region
public import Computation.Algebraic.Routine
public import Computation.Algebraic.Search
public import Computation.Algebraic.Stride
public import Computation.Algebraic.Transfer
public import Algorithms.Numerics.Denominator.Work
public import Computation.RAM.Bounds
public import Computation.Memory.Footprint
public import Computation.Memory.Peak
public import Computation.RAM.Recursion
public import Computation.RAM.Registers
public import Computation.Random.Online.Tally
public import Computation.Random.Online.Rejection
public import Computation.Random.Online.Space
public import Computation.Random.Online.Expectation
public import Computation.IntegerSearch.Floor
public import Computation.IntegerSearch.Count
public import Computation.Rational.Block
public import Computation.Random.Sampling.Law
public import Computation.Random.Sampling.Prefix
public import Computation.Random.Sampling.SharedTape
public import Computation.Random.Sampling.Words.Client
public import Computation.Random.Sampling.Weighted.Law

/-!
# Verified programs on CSLib Frontier

`RAMLib.Program` proves instruction-set independent rules. `GenericRAM`
tracks register and memory effects. `Algebraic` specializes these to
field operations, arrays and encoded results. Follow `Algebraic.Negation`
for a first program and `Sampling.Law` for a probabilistic contract.
-/
